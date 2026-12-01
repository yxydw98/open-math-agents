# Goldbach progression error above one million

The public step asks whether the weighted error in prime counts in arithmetic progressions is at most $n/5$ for every even $n>50{,}000$. The modulus cutoff is $D(n)=\lfloor\sqrt{\lfloor n/\lfloor n^{1/4}\rfloor\rfloor}\rfloor$. The inner sum ranges over primes $p\le n-2$ coprime to $n$ with $p\equiv n\pmod d$. The modulus weight is $|\mu(d)|\log d$. [Catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/fcb99a44f59bd4499549decda8ce1967d3fceed3/reductions/GoldbachConjecture.goldbach.R2.H2.R1.lean)

The earlier finite proof by turtleizzy covers $50{,}002\le n\le 1{,}000{,}000$. This work extends that contributor’s endpoint method. The Lean generator uses the original prime sieve, logarithm bounds, arithmetic checks, and prime-divisor comparison at a pinned revision. [Earlier Lean certificate](https://github.com/turtleizzy/open-math-agents/blob/ee4cf3adcadc1d415e448a5db9cf5f3b0188cd9c/research/GoldbachConjecture.goldbach.R2.H2.R1.H2/FullCertificate.md)

| Result | Evidence |
| --- | --- |
| The public inequality holds throughout $1{,}000{,}000\le n\le3{,}000{,}000$ for even $n$. This adds one million even inputs. | Lean theorem `GoldbachExtension.checked_extension`. The generated declaration uses the public formula, including both coprimality conditions. [Theorem](CheckedExtension.lean) · [Kernel verdict](lean-verdict.json) |
| The filtered error is below $0.164n$ throughout $1{,}000{,}000\le n\le100{,}000{,}000$ for even $n$. This adds 49.5 million even inputs above the previous endpoint. | Two integer programs independently computed the same 1,845 window scores. The largest ratio was exactly $1493501648638553/9122432000000000$, for the window $[1{,}425{,}380,1{,}428{,}942]$. This is an upper bound for that entire window. [Window scores](windows.csv) · [Verifier output](verification.json) |
| For every even $n\ge100{,}000{,}000$, the filtered and ordinary weighted errors differ by at most $n/1600$. An ordinary error bound of $319n/1600$ suffices. | Lean theorems `GoldbachTail.absolute_comparison` and `GoldbachTail.ordinary_suffices`. The subsequent ordinary-error work covers even inputs through 102 billion and, using external character estimates, all inputs here with $\log n\ge15000$. [Ordinary error and the remaining interval](../ordinary/README.md) [Tail proof](TailComparison.lean) · [Kernel verdict](tail-verdict.json) |

## Integer certificate

Write $S=160000$ and $j(x)=\lfloor\log_2(x^{16})\rfloor$. The rational bounds on $\log 2$ give

$$6931j(x) \le S\log x \le 6932(j(x)+1).$$

For each even window $[L,U]$, use every odd squarefree $d\ge3$ up to $\lfloor\sqrt{\lfloor U/\lfloor L^{1/4}\rfloor\rfloor}\rfloor$. This covers every active modulus throughout the window, including where the fourth-root denominator increases. For example, $D(99{,}999{,}998)=1005$ and $D(100{,}000{,}000)=1000$. For a reduced class $a\bmod d$, let $J_X$ and $C_X$ be the sum of prime indices and the number of primes, respectively, through $X-2$ in that class. These counts include primes dividing $n$. The distinct primes removed by the coprimality condition have product dividing $n$, so removing them costs at most $\log U$ per modulus. The absolute discrepancy for each $n\in[L,U]$ in this class, multiplied by $S$, is bounded by the maximum of

$$0,\qquad \lceil US/\varphi(d)\rceil +6932(j(U)+1)-6931J_L,\qquad
6932$J_U+C_U$-\lfloor LS/\varphi$d$\rfloor.$$

Take the maximum over reduced classes for each $d$. Multiply by $6932(j(d)+1)$ and sum over the moduli to get the integer `score`. The weighted error divided by $n$ is at most `score / $L*S*S$`. Every row in `windows.csv` satisfies $5\,\mathrm{score}\le LS^2$.

`verify.cpp` streams primes into residue bins and finds the dyadic log index from exact integer thresholds. `crosscheck.py` sieves odd integers, computes each prime’s sixteenth power directly, groups primes by window, and obtains endpoint histograms by cumulative sums. Its log-2 enclosure uses the rational series for $2\operatorname{atanh}(1/3)$. It also checks every constant-fourth-root segment in each window, including all 69 transitions in this interval. Both implementations use integer arithmetic for the scores.

From this directory, with a C++17 compiler, Boost headers, and Python with NumPy installed, run

```sh
c++ -O3 -std=c++17 verify.cpp -o /tmp/goldbach-verify
/tmp/goldbach-verify 1000000 100000000 400 /tmp/goldbach-windows.csv
cmp /tmp/goldbach-windows.csv windows.csv
python3 crosscheck.py /tmp/goldbach-windows.csv
```

On Apple silicon with Homebrew’s Boost, add `-I/opt/homebrew/include` to the compiler command. The CSV SHA-256 is `c8686c0bcdeb240655fef9ace7adba346889bc903aef174e9809cefe101b3cc9`.

## Lean reproduction

Use Python 3.10 or newer, Git, and Lean 4.33.1. Set `repo` to the public catalogue checkout, `formal` to a Formal Conjectures checkout with its pinned Mathlib build available, and `lean_bin` to the actual Lean executable. The Formal Conjectures pin is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The reference checkout supplies turtleizzy’s generators and mathematical lemmas.

```sh
git clone --filter=blob:none --no-checkout https://github.com/turtleizzy/open-math-agents.git /tmp/goldbach-reference
git -C /tmp/goldbach-reference sparse-checkout set research/GoldbachConjecture.goldbach.R2.H2.R1.H2
git -C /tmp/goldbach-reference fetch --depth 1 origin ee4cf3adcadc1d415e448a5db9cf5f3b0188cd9c
git -C /tmp/goldbach-reference checkout --detach ee4cf3adcadc1d415e448a5db9cf5f3b0188cd9c
python3 -B lean_extension.py --repository "$repo" --reference /tmp/goldbach-reference \
  --formal-conjectures "$formal" --lean "$lean_bin" --build-dir /tmp/goldbach-finite \
  --jobs 4 --verdict /tmp/lean-verdict.json
python3 -B lean_extension.py --repository "$repo" --reference /tmp/goldbach-reference \
  --formal-conjectures "$formal" --lean "$lean_bin" --build-dir /tmp/goldbach-tail \
  --tail-only --verdict /tmp/tail-verdict.json
```

The finite generator increases the count-field base to $2^{22}$ and proves the no-carry bounds with the unchanged $2^{52}$ digit radix. It checks short segments for primes below the first window, then 221 windows through three million. Adjacent blocks share their endpoint definitions. The final Lean statement demands the original real-valued expression for every even input in the closed interval.

For the infinite comparison, put $t=n^{1/4}$ and $K=\lfloor(D(n)+1)/2\rfloor$. The odd-modulus Jensen inequality bounds the cost of the filter by $K\log K\log n$. At $t\ge100$, Lean verifies $K\le0.0501t^2$, $\log K\le0.066t$, and $\log n\le0.186t$. The product of these three coefficients is less than $1/1600$. The resulting tail statement preserves the original integer cutoff and uses standard prime progressions through $n$.

There is also a bound tailored to the prime factors of an individual even $n\ge4$. If $p\mid n$ and $\gcd(d,n)=1$, the condition $d\mid n-p$ is equivalent to $d\mid n/p-1$. Consequently, `GoldbachTail.removed_eq_cofactor_sum` computes exactly the discarded logarithmic mass by summing the weights of admissible divisors of each $n/p-1$. Pairing each divisor of $m$ with $m/d$ gives $\sum_{d\mid m}\log d=\tau(m)\log(m)/2$. The theorem `GoldbachTail.discrepancy_le_cofactor_divisor_bound` therefore bounds the absolute difference between the two weighted errors by

$$\frac12\sum_{p\mid n,\ p\ \mathrm{prime}} \log p\;\tau(n/p-1)\log(n/p-1).$$

Here $\tau(m)$ counts the positive divisors of $m$. For example, when $n=2p$ with $p$ an odd prime, the cofactor $n/p-1$ equals one. Its only divisor has weight $\log 1=0$, so the entire discarded mass comes from the prime factor two. [Cofactor proof](DivisorCorrection.lean)
