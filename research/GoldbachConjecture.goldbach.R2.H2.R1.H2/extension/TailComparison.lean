import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

/-!
An explicit prime-divisor budget above 10^8 for the catalogue's Goldbach
progression error. The prime-factor splitting, comparison of endpoint
conventions, and odd-modulus Jensen bound are due to turtleizzy.
-/

namespace GoldbachTail
open Finset OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

def cutoff (n : ℕ) := Nat.sqrt (n / n.sqrt.sqrt)
def moduli (n : ℕ) := (Icc 1 (cutoff n)).filter fun d => Nat.Coprime d n
noncomputable def weight (d : ℕ) := |(ArithmeticFunction.moebius d : ℝ)| * Real.log d

noncomputable def filtered (n : ℕ) : ℝ :=
  ∑ d ∈ moduli n, weight d * |(∑ p ∈ (Icc 1 (n-2)).filter
    (fun p => Nat.Prime p ∧ Nat.Coprime p n ∧ d ∣ n-p), Real.log (p : ℝ)) - n/(d.totient : ℝ)|

noncomputable def ordinary (n : ℕ) : ℝ :=
  ∑ d ∈ moduli n, weight d * |(∑ p ∈ (range (n+1)).filter
    (fun p => Nat.Prime p ∧ Nat.ModEq d p n), Real.log (p : ℝ)) - n/(d.totient : ℝ)|

noncomputable def removed (n : ℕ) : ℝ :=
  ∑ d ∈ moduli n, weight d * ∑ p ∈ n.primeFactors.filter (fun p => d ∣ n-p), Real.log p

theorem divisor_budget {n : ℕ} (hn : 100000000 ≤ n) :
    let K := (cutoff n + 1)/2
    (K : ℝ) * Real.log K * Real.log n ≤ (n : ℝ)/1600 := by
  let D := cutoff n
  let K := (D + 1)/2
  change (K : ℝ) * Real.log K * Real.log n ≤ (n : ℝ)/1600
  have hnr : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let t := Real.sqrt (Real.sqrt (n : ℝ))
  have ht : 100 ≤ t := Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by nlinarith))
  have ht0 : 0 < t := by linarith
  have htsq : t^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hnsq := Real.sq_sqrt hn0.le
  have hden : 100 ≤ n.sqrt.sqrt := by rw [Nat.le_sqrt, Nat.le_sqrt]; omega
  have hdsq : D^2 * 100 ≤ n :=
    (Nat.mul_le_mul (Nat.sqrt_le' _) hden).trans (Nat.div_mul_le_self _ _)
  have hd : (D : ℝ) ≤ 0.1 * Real.sqrt n := by
    have h : (D : ℝ)^2 * 100 ≤ n := by exact_mod_cast hdsq
    have hroot := Real.le_sqrt_of_sq_le (show (10*(D : ℝ))^2 ≤ n by nlinarith)
    linarith
  have hk : (K : ℝ) ≤ 0.0501 * Real.sqrt n := by
    have h : K * 2 ≤ D+1 := Nat.div_mul_le_self _ _
    have h' : (K : ℝ)*2 ≤ (D : ℝ)+1 := by exact_mod_cast h
    have hr : 10000 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  by_cases hk0 : K = 0
  · simp [hk0]
    positivity
  have hlog100 : Real.log 100 ≤ 4.64 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100/128)
    rw [Real.log_div (by norm_num) (by norm_num), show (128:ℝ) = 2^7 by norm_num,
      Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hlogt : Real.log t ≤ t/100 + 3.64 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < t/100 by positivity)
    rw [Real.log_div ht0.ne' (by norm_num)] at h
    linarith
  have hln : Real.log (n : ℝ) ≤ 0.186 * t := by
    have h : Real.log t = Real.log (n : ℝ)/2/2 := by
      simp only [t, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn0.le]
    linarith
  have hlk : Real.log (K : ℝ) ≤ 0.066 * t := by
    have hle : (K : ℝ) ≤ t^2/16 := by rw [htsq]; linarith [Real.sqrt_nonneg (n:ℝ)]
    have h := Real.log_le_log (show 0 < (K:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hk0) hle
    rw [Real.log_div (by positivity) (by norm_num), show (16:ℝ) = 2^4 by norm_num,
      Real.log_pow, Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hkl := mul_le_mul hk hlk (Real.log_natCast_nonneg K) (by positivity)
  calc
    _ ≤ (0.0501 * Real.sqrt n * (0.066*t)) * (0.186*t) :=
      mul_le_mul hkl hln (Real.log_natCast_nonneg _) (by positivity)
    _ = (0.0501 * 0.066 * 0.186) * n := by
      calc
        _ = (0.0501 * 0.066 * 0.186) * (Real.sqrt n * t^2) := by ring
        _ = _ := by rw [htsq, ← sq, hnsq]
    _ ≤ _ := by linarith

theorem abs_filtered_sub_ordinary_le_removed {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    |filtered n - ordinary n| ≤ removed n := by
  unfold filtered ordinary removed
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  by_cases hone : d = 1
  · simp [hone, weight]
  have hd1 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hfull := exact_standardTheta hn he (show 2 ≤ d by omega)
  rw [← hfull, ← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ weight d from
    mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d))]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d))
  let good := ∑ p ∈ (Icc 1 (n-2)).filter
    (fun p => Nat.Prime p ∧ Nat.Coprime p n ∧ d ∣ n-p), Real.log (p:ℝ)
  let e := ∑ p ∈ n.primeFactors.filter (fun p => d ∣ n-p), Real.log (p:ℝ)
  let center := (n:ℝ)/(d.totient:ℝ)
  have he0 : 0 ≤ e := sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  rw [theta_split hn he d]
  change abs (|good - center| - |good + e - center|) ≤ e
  have diff : |(good-center) - (good+e-center)| = e := by
    rw [show (good-center) - (good+e-center) = -e by ring, abs_neg, abs_of_nonneg he0]
  have h₁ := abs_sub_abs_le_abs_sub (good-center) (good+e-center)
  have h₂ := abs_sub_abs_le_abs_sub (good+e-center) (good-center)
  rw [abs_sub_comm (good+e-center) (good-center), diff] at h₂
  rw [diff] at h₁
  exact abs_le.mpr ⟨by linarith, h₁⟩

theorem removed_le_uniform {n : ℕ} (hn : 100000000 ≤ n) (he : Even n) :
    removed n ≤ (n:ℝ)/1600 := by
  let K := (cutoff n + 1)/2
  have hpos {d : ℕ} (hd : d ∈ moduli n) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hweight (d : ℕ) : 0 ≤ weight d := mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)
  have hsum : ∑ d ∈ moduli n, weight d ≤ (K : ℝ)*Real.log K := by
    apply le_trans _ (odd_log_sum_jensen (cutoff n) (moduli n) ?_)
    · apply sum_le_sum
      intro d _
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa [weight] using mul_le_mul_of_nonneg_right hmu (Real.log_natCast_nonneg d)
    · intro d hd
      obtain ⟨hi,hc⟩ := mem_filter.mp hd
      exact ⟨hpos hd, (mem_Icc.mp hi).2, (hc.of_dvd_right he.two_dvd).odd_of_right⟩
  calc
    removed n ≤ ∑ d ∈ moduli n, weight d * Real.log n := by
      apply sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left (correction_le_log (by omega : 0 < n) d) (hweight d)
    _ = (∑ d ∈ moduli n, weight d) * Real.log n := (sum_mul ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum (Real.log_natCast_nonneg n)).trans (divisor_budget hn)

theorem absolute_comparison {n : ℕ} (hn : 100000000 ≤ n) (he : Even n) :
    |filtered n - ordinary n| ≤ (n:ℝ)/1600 :=
  (abs_filtered_sub_ordinary_le_removed (by omega) he).trans (removed_le_uniform hn he)

theorem filtered_le_ordinary {n : ℕ} (hn : 100000000 ≤ n) (he : Even n) :
    filtered n ≤ ordinary n + (n:ℝ)/1600 := by
  have h := (abs_le.mp (absolute_comparison hn he)).2
  linarith

theorem ordinary_suffices {n : ℕ} (hn : 100000000 ≤ n) (he : Even n)
    (h : ordinary n ≤ (319/1600 : ℝ)*n) : filtered n ≤ (1/5 : ℝ)*n := by
  linarith [filtered_le_ordinary hn he]

theorem public_step_of_tail
    (finite : ∀ n : ℕ, 50000 < n → n < 100000000 → Even n → filtered n ≤ (1/5 : ℝ)*n)
    (tail : ∀ n : ℕ, 100000000 ≤ n → Even n → ordinary n ≤ (319/1600 : ℝ)*n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 := by
  intro n hn he
  change filtered n ≤ (1/5 : ℝ)*n
  by_cases hcut : n < 100000000
  · exact finite n hn hcut he
  · exact ordinary_suffices (by omega) he (tail n (by omega) he)

#print axioms GoldbachTail.divisor_budget
#print axioms GoldbachTail.absolute_comparison
#print axioms GoldbachTail.filtered_le_ordinary
#print axioms GoldbachTail.ordinary_suffices
#print axioms GoldbachTail.public_step_of_tail

end GoldbachTail
