import WindowRowsE000
import FullWindowChecksE000
import WindowRowsE001
import FullWindowChecksE001
import WindowRowsE002
import FullWindowChecksE002
import WindowRowsE003
import FullWindowChecksE003
import WindowRowsE004
import FullWindowChecksE004
import WindowRowsE005
import FullWindowChecksE005
import WindowRowsE006
import FullWindowChecksE006
import WindowRowsE007
import FullWindowChecksE007
import WindowRowsE008
import FullWindowChecksE008
import WindowRowsE009
import FullWindowChecksE009
import WindowRowsE010
import FullWindowChecksE010
import WindowRowsE011
import FullWindowChecksE011
import WindowRowsE012
import FullWindowChecksE012
import WindowRowsE013
import FullWindowChecksE013
import WindowRowsE014
import FullWindowChecksE014
import WindowRowsE015
import FullWindowChecksE015
import WindowRowsE016
import FullWindowChecksE016
import WindowRowsE017
import FullWindowChecksE017
import WindowRowsE018
import FullWindowChecksE018
import WindowRowsE019
import FullWindowChecksE019
import WindowRowsE020
import FullWindowChecksE020
import WindowRowsE021
import FullWindowChecksE021
import WindowRowsE022
import FullWindowChecksE022
import WindowRowsE023
import FullWindowChecksE023
import WindowRowsE024
import FullWindowChecksE024
import WindowRowsE025
import FullWindowChecksE025
import WindowRowsE026
import FullWindowChecksE026
import WindowRowsE027
import FullWindowChecksE027
import WindowRowsE028
import FullWindowChecksE028
import WindowRowsE029
import FullWindowChecksE029
import WindowRowsE030
import FullWindowChecksE030
import WindowRowsE031
import FullWindowChecksE031
import WindowRowsE032
import FullWindowChecksE032
import WindowRowsE033
import FullWindowChecksE033
import WindowRowsE034
import FullWindowChecksE034
import WindowRowsE035
import FullWindowChecksE035
import WindowRowsE036
import FullWindowChecksE036
import WindowRowsE037
import FullWindowChecksE037
import WindowRowsE038
import FullWindowChecksE038
import WindowRowsE039
import FullWindowChecksE039
import WindowRowsE040
import FullWindowChecksE040
import WindowRowsE041
import FullWindowChecksE041
import WindowRowsE042
import FullWindowChecksE042
import WindowRowsE043
import FullWindowChecksE043
import WindowRowsE044
import FullWindowChecksE044
import WindowRowsE045
import FullWindowChecksE045
import WindowRowsE046
import FullWindowChecksE046
import WindowRowsE047
import FullWindowChecksE047
import WindowRowsE048
import FullWindowChecksE048
import WindowRowsE049
import FullWindowChecksE049
import WindowRowsE050
import FullWindowChecksE050
import WindowRowsE051
import FullWindowChecksE051
import WindowRowsE052
import FullWindowChecksE052
import WindowRowsE053
import FullWindowChecksE053
import WindowRowsE054
import FullWindowChecksE054
import WindowRowsE055
import FullWindowChecksE055

/-! The catalogue's filtered progression error for even inputs from one million through three million. -/

namespace GoldbachExtension
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

open GoldbachFinite
theorem checked_extension :
  ∀ n : ℕ, 1000000 ≤ n → n ≤ 3000000 → Even n →
    (∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤ (1 : ℝ) / 5 * n := by
  intro n hl hu he
  change filteredWeight n ≤ (1/5:ℝ)*n
  by_cases hE000 : n ≤ 1020148
  · exact ShardE000.range_of_rows ShardE000.rows_ok (by omega) hE000 he
  by_cases hE001 : n ≤ 1040700
  · exact ShardE001.range_of_rows ShardE001.rows_ok (by omega) hE001 he
  by_cases hE002 : n ≤ 1061664
  · exact ShardE002.range_of_rows ShardE002.rows_ok (by omega) hE002 he
  by_cases hE003 : n ≤ 1083054
  · exact ShardE003.range_of_rows ShardE003.rows_ok (by omega) hE003 he
  by_cases hE004 : n ≤ 1104874
  · exact ShardE004.range_of_rows ShardE004.rows_ok (by omega) hE004 he
  by_cases hE005 : n ≤ 1127132
  · exact ShardE005.range_of_rows ShardE005.rows_ok (by omega) hE005 he
  by_cases hE006 : n ≤ 1149840
  · exact ShardE006.range_of_rows ShardE006.rows_ok (by omega) hE006 he
  by_cases hE007 : n ≤ 1173004
  · exact ShardE007.range_of_rows ShardE007.rows_ok (by omega) hE007 he
  by_cases hE008 : n ≤ 1196636
  · exact ShardE008.range_of_rows ShardE008.rows_ok (by omega) hE008 he
  by_cases hE009 : n ≤ 1220744
  · exact ShardE009.range_of_rows ShardE009.rows_ok (by omega) hE009 he
  by_cases hE010 : n ≤ 1245338
  · exact ShardE010.range_of_rows ShardE010.rows_ok (by omega) hE010 he
  by_cases hE011 : n ≤ 1270428
  · exact ShardE011.range_of_rows ShardE011.rows_ok (by omega) hE011 he
  by_cases hE012 : n ≤ 1296022
  · exact ShardE012.range_of_rows ShardE012.rows_ok (by omega) hE012 he
  by_cases hE013 : n ≤ 1322134
  · exact ShardE013.range_of_rows ShardE013.rows_ok (by omega) hE013 he
  by_cases hE014 : n ≤ 1348772
  · exact ShardE014.range_of_rows ShardE014.rows_ok (by omega) hE014 he
  by_cases hE015 : n ≤ 1375944
  · exact ShardE015.range_of_rows ShardE015.rows_ok (by omega) hE015 he
  by_cases hE016 : n ≤ 1403666
  · exact ShardE016.range_of_rows ShardE016.rows_ok (by omega) hE016 he
  by_cases hE017 : n ≤ 1431948
  · exact ShardE017.range_of_rows ShardE017.rows_ok (by omega) hE017 he
  by_cases hE018 : n ≤ 1460796
  · exact ShardE018.range_of_rows ShardE018.rows_ok (by omega) hE018 he
  by_cases hE019 : n ≤ 1490228
  · exact ShardE019.range_of_rows ShardE019.rows_ok (by omega) hE019 he
  by_cases hE020 : n ≤ 1520252
  · exact ShardE020.range_of_rows ShardE020.rows_ok (by omega) hE020 he
  by_cases hE021 : n ≤ 1550880
  · exact ShardE021.range_of_rows ShardE021.rows_ok (by omega) hE021 he
  by_cases hE022 : n ≤ 1582128
  · exact ShardE022.range_of_rows ShardE022.rows_ok (by omega) hE022 he
  by_cases hE023 : n ≤ 1614004
  · exact ShardE023.range_of_rows ShardE023.rows_ok (by omega) hE023 he
  by_cases hE024 : n ≤ 1646524
  · exact ShardE024.range_of_rows ShardE024.rows_ok (by omega) hE024 he
  by_cases hE025 : n ≤ 1679698
  · exact ShardE025.range_of_rows ShardE025.rows_ok (by omega) hE025 he
  by_cases hE026 : n ≤ 1713542
  · exact ShardE026.range_of_rows ShardE026.rows_ok (by omega) hE026 he
  by_cases hE027 : n ≤ 1748066
  · exact ShardE027.range_of_rows ShardE027.rows_ok (by omega) hE027 he
  by_cases hE028 : n ≤ 1783288
  · exact ShardE028.range_of_rows ShardE028.rows_ok (by omega) hE028 he
  by_cases hE029 : n ≤ 1819218
  · exact ShardE029.range_of_rows ShardE029.rows_ok (by omega) hE029 he
  by_cases hE030 : n ≤ 1855872
  · exact ShardE030.range_of_rows ShardE030.rows_ok (by omega) hE030 he
  by_cases hE031 : n ≤ 1893264
  · exact ShardE031.range_of_rows ShardE031.rows_ok (by omega) hE031 he
  by_cases hE032 : n ≤ 1931410
  · exact ShardE032.range_of_rows ShardE032.rows_ok (by omega) hE032 he
  by_cases hE033 : n ≤ 1970324
  · exact ShardE033.range_of_rows ShardE033.rows_ok (by omega) hE033 he
  by_cases hE034 : n ≤ 2010024
  · exact ShardE034.range_of_rows ShardE034.rows_ok (by omega) hE034 he
  by_cases hE035 : n ≤ 2050524
  · exact ShardE035.range_of_rows ShardE035.rows_ok (by omega) hE035 he
  by_cases hE036 : n ≤ 2091838
  · exact ShardE036.range_of_rows ShardE036.rows_ok (by omega) hE036 he
  by_cases hE037 : n ≤ 2133986
  · exact ShardE037.range_of_rows ShardE037.rows_ok (by omega) hE037 he
  by_cases hE038 : n ≤ 2176982
  · exact ShardE038.range_of_rows ShardE038.rows_ok (by omega) hE038 he
  by_cases hE039 : n ≤ 2220846
  · exact ShardE039.range_of_rows ShardE039.rows_ok (by omega) hE039 he
  by_cases hE040 : n ≤ 2265592
  · exact ShardE040.range_of_rows ShardE040.rows_ok (by omega) hE040 he
  by_cases hE041 : n ≤ 2311240
  · exact ShardE041.range_of_rows ShardE041.rows_ok (by omega) hE041 he
  by_cases hE042 : n ≤ 2357810
  · exact ShardE042.range_of_rows ShardE042.rows_ok (by omega) hE042 he
  by_cases hE043 : n ≤ 2405316
  · exact ShardE043.range_of_rows ShardE043.rows_ok (by omega) hE043 he
  by_cases hE044 : n ≤ 2453780
  · exact ShardE044.range_of_rows ShardE044.rows_ok (by omega) hE044 he
  by_cases hE045 : n ≤ 2503220
  · exact ShardE045.range_of_rows ShardE045.rows_ok (by omega) hE045 he
  by_cases hE046 : n ≤ 2553658
  · exact ShardE046.range_of_rows ShardE046.rows_ok (by omega) hE046 he
  by_cases hE047 : n ≤ 2605114
  · exact ShardE047.range_of_rows ShardE047.rows_ok (by omega) hE047 he
  by_cases hE048 : n ≤ 2657604
  · exact ShardE048.range_of_rows ShardE048.rows_ok (by omega) hE048 he
  by_cases hE049 : n ≤ 2711154
  · exact ShardE049.range_of_rows ShardE049.rows_ok (by omega) hE049 he
  by_cases hE050 : n ≤ 2765780
  · exact ShardE050.range_of_rows ShardE050.rows_ok (by omega) hE050 he
  by_cases hE051 : n ≤ 2821508
  · exact ShardE051.range_of_rows ShardE051.rows_ok (by omega) hE051 he
  by_cases hE052 : n ≤ 2878360
  · exact ShardE052.range_of_rows ShardE052.rows_ok (by omega) hE052 he
  by_cases hE053 : n ≤ 2936356
  · exact ShardE053.range_of_rows ShardE053.rows_ok (by omega) hE053 he
  by_cases hE054 : n ≤ 2995520
  · exact ShardE054.range_of_rows ShardE054.rows_ok (by omega) hE054 he
  exact ShardE055.range_of_rows ShardE055.rows_ok (by omega) hu he

#print axioms GoldbachExtension.checked_extension

end GoldbachExtension
