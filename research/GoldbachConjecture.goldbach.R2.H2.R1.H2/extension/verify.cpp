// Endpoint certificate for the H2 weighted Goldbach progression error.
// The dyadic logarithm enclosure and endpoint method are due to @turtleizzy.
#include <algorithm>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using boost::multiprecision::cpp_int;
using I64 = std::int64_t;
using Wide = __int128_t;
constexpr I64 scale = 160000;

int integer_sqrt(int x) {
    int lo = 0, hi = x + 1;
    while (hi - lo > 1) {
        int mid = lo + (hi - lo) / 2;
        if (I64(mid) * mid <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

// starts[k] is the smallest positive x with x^16 >= 2^k, or upper+1.
std::vector<int> log_thresholds(int upper) {
    std::vector<int> starts;
    for (int k = 0; ; ++k) {
        cpp_int threshold = cpp_int(1) << k;
        int lo = 0, hi = upper + 1;
        while (hi - lo > 1) {
            int mid = lo + (hi - lo) / 2;
            cpp_int power = mid;
            for (int j = 0; j < 4; ++j) power *= power;
            if (power >= threshold) hi = mid;
            else lo = mid;
        }
        starts.push_back(hi);
        if (hi > upper) return starts;
    }
}

int log_index(const std::vector<int>& starts, int x) {
    return int(std::upper_bound(starts.begin(), starts.end(), x) - starts.begin()) - 1;
}

I64 log_hi(const std::vector<int>& starts, int x) {
    return 6932LL * (1 + log_index(starts, x));
}

struct Prime {
    int value;
    int index;
};

std::vector<Prime> prime_table(int upper, const std::vector<int>& starts) {
    std::vector<bool> composite(upper + 1, false);
    for (int p = 2; p <= integer_sqrt(upper); ++p) {
        if (!composite[p]) {
            for (int j = p * p; j <= upper; j += p) composite[j] = true;
        }
    }
    std::vector<Prime> primes;
    int k = 0;
    for (int p = 2; p <= upper; ++p) {
        if (composite[p]) continue;
        while (starts[k + 1] <= p) ++k;
        primes.push_back({p, k});
    }
    return primes;
}

bool squarefree(int d) {
    for (int p = 2; p * p <= d; ++p) {
        if (d % (p * p) == 0) return false;
    }
    return true;
}

struct Window {
    int lo, hi, cutoff;
    I64 log_hi_endpoint;
    Wide score = 0;
};

struct Bin {
    I64 indices = 0;
    int count = 0;
};

void add_modulus(int d, const std::vector<int>& starts, const std::vector<Prime>& primes,
                 std::vector<Window>& windows, bool ordinary) {
    std::vector<int> reduced;
    for (int a = 1; a < d; ++a) {
        if (std::gcd(a, d) == 1) reduced.push_back(a);
    }
    const I64 phi = reduced.size();
    const I64 weight = log_hi(starts, d);
    std::vector<Bin> bins(d);
    std::size_t next = 0;
    auto include_through = [&](int endpoint) {
        while (next < primes.size() && primes[next].value <= endpoint) {
            auto prime = primes[next++];
            auto& bin = bins[prime.value % d];
            bin.indices += prime.index;
            ++bin.count;
        }
    };
    for (auto& window : windows) {
        if (d > window.cutoff) continue;
        include_through(window.lo - (ordinary ? 0 : 2));
        I64 min_indices = bins[reduced.front()].indices;
        for (int a : reduced) min_indices = std::min(min_indices, bins[a].indices);
        const I64 deficit = (window.hi * scale + phi - 1) / phi + window.log_hi_endpoint
                          - 6931 * min_indices;
        include_through(window.hi - (ordinary ? 0 : 2));
        I64 max_tags = 0;
        for (int a : reduced) max_tags = std::max(max_tags, bins[a].indices + bins[a].count);
        const I64 excess = 6932 * max_tags - window.lo * scale / phi;
        window.score += Wide(weight) * std::max({I64(0), deficit, excess});
    }
}

std::string decimal(Wide value) {
    std::string digits;
    do {
        digits.push_back(char('0' + value % 10));
        value /= 10;
    } while (value);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

int read_integer(const char* arg) {
    std::size_t used;
    int value = std::stoi(arg, &used);
    if (used != std::string(arg).size()) throw std::invalid_argument("expected an integer");
    return value;
}

int main(int argc, char** argv) try {
    const bool ordinary = argc == 6 && std::string(argv[5]) == "--ordinary";
    if (argc != 5 && !ordinary)
        throw std::invalid_argument("usage: verify LOWER UPPER WIDTH_DIVISOR WINDOWS.csv [--ordinary]");
    int lower = read_integer(argv[1]), upper = read_integer(argv[2]), divisor = read_integer(argv[3]);
    const int limit = ordinary ? 1000000000 : 100000000;
    if (lower < 4 || lower >= upper || upper > limit || lower % 2 || upper % 2 || divisor < 1)
        throw std::invalid_argument("invalid endpoints or width divisor for this mode");
    auto starts = log_thresholds(upper);
    auto primes = prime_table(upper - (ordinary ? 0 : 2), starts);
    std::vector<Window> windows;
    int max_cutoff = 0;
    for (int lo = lower; lo < upper; ) {
        int hi = std::min(upper, lo + std::max(2, (lo / divisor / 2) * 2));
        // The numerator increases, while the fourth-root denominator can jump.
        int cutoff = integer_sqrt(hi / integer_sqrt(integer_sqrt(lo)));
        windows.push_back({lo, hi, cutoff, ordinary ? 0 : log_hi(starts, hi)});
        max_cutoff = std::max(max_cutoff, cutoff);
        lo = hi;
    }
    for (int d = 3; d <= max_cutoff; d += 2) {
        if (squarefree(d)) add_modulus(d, starts, primes, windows, ordinary);
    }
    std::ofstream csv(argv[4]);
    if (!csv) throw std::runtime_error("could not open output file");
    csv << "lower,upper,cutoff,score,denominator\n";
    const Window* worst = &windows.front();
    int failed = 0;
    for (const auto& w : windows) {
        const Wide denominator = Wide(w.lo) * scale * scale;
        if (ordinary ? 1600 * w.score > 319 * denominator : 5 * w.score > denominator) ++failed;
        if (w.score * worst->lo > worst->score * w.lo) worst = &w;
        csv << w.lo << ',' << w.hi << ',' << w.cutoff << ',' << decimal(w.score) << ','
            << decimal(denominator) << '\n';
    }
    csv.close();
    if (!csv) throw std::runtime_error("could not write window certificate");
    std::cout << "{\"lower\":" << lower << ",\"upper\":" << upper
              << ",\"width_divisor\":" << divisor << ",\"windows\":" << windows.size()
              << (ordinary ? ",\"target\":\"ordinary\",\"prime_count_through_upper\":"
                           : ",\"prime_count_through_upper_minus_two\":") << primes.size()
              << ",\"maximum_cutoff\":" << max_cutoff << ",\"failed_windows\":" << failed
              << ",\"worst_lower\":" << worst->lo << ",\"worst_upper\":" << worst->hi
              << ",\"worst_score\":" << decimal(worst->score)
              << ",\"worst_denominator\":" << decimal(Wide(worst->lo) * scale * scale) << "}\n";
    return failed ? 1 : 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
