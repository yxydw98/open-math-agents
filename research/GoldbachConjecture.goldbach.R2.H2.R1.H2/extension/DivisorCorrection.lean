import TailComparison

/-! Computing the discarded logarithmic mass by divisors of the cofactors. -/

namespace GoldbachTail
open Finset

theorem cofactor_dvd_iff {n d p : ℕ} (hp : p ∣ n) (hd : d.Coprime n) :
    d ∣ n-p ↔ d ∣ n/p-1 := by
  have h : n-p = p*(n/p-1) := by
    rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm p (n/p), Nat.div_mul_cancel hp]
  rw [h, (hd.of_dvd_right hp).dvd_mul_left]

theorem removed_eq_cofactor_sum (n : ℕ) :
    removed n = ∑ p ∈ n.primeFactors, Real.log p *
      ∑ d ∈ (moduli n).filter (fun d => d ∣ n/p-1), weight d := by
  unfold removed
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro d hd
  have h := cofactor_dvd_iff (Nat.dvd_of_mem_primeFactors hp) (mem_filter.mp hd).2
  by_cases hx : d ∣ n-p
  · simp only [if_pos hx, if_pos (h.mp hx), mul_comm (weight d) (Real.log p)]
  · have hy : ¬ d ∣ n/p-1 := mt h.mpr hx
    simp only [if_neg hx, if_neg hy]

theorem sum_log_divisors {m : ℕ} (hm : 0 < m) :
    ∑ d ∈ m.divisors, Real.log d = (m.divisors.card : ℝ)*Real.log m/2 := by
  have hmirror : (∑ d ∈ m.divisors, Real.log d) = ∑ d ∈ m.divisors, Real.log (m/d : ℕ) :=
    (Nat.sum_divisorsAntidiagonal (n:=m) (fun d _ => Real.log d)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (n:=m) (fun d _ => Real.log d))
  have hpair (d : ℕ) (hd : d ∈ m.divisors) : Real.log d + Real.log (m/d : ℕ) = Real.log m := by
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdpos := Nat.pos_of_mem_divisors hd
    have hqpos := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
    rw [← Real.log_mul (by exact_mod_cast hdpos.ne') (by exact_mod_cast hqpos.ne'),
        ← Nat.cast_mul, Nat.mul_comm d (m/d), Nat.div_mul_cancel hdvd]
  have htotal : (∑ d ∈ m.divisors, Real.log d) + (∑ d ∈ m.divisors, Real.log d) =
      (m.divisors.card : ℝ)*Real.log m := calc
    _ = ∑ d ∈ m.divisors, (Real.log d + Real.log (m/d : ℕ)) := by
      rw [sum_add_distrib, ← hmirror]
    _ = ∑ _d ∈ m.divisors, Real.log m := sum_congr rfl hpair
    _ = _ := by simp
  linarith

theorem removed_le_cofactor_divisor_bound {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    removed n ≤ ∑ p ∈ n.primeFactors, Real.log p *
      ((((n/p-1).divisors.card : ℝ) * Real.log (n/p-1 : ℕ))/2) := by
  rw [removed_eq_cofactor_sum]
  apply sum_le_sum
  intro p hp
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  have hpne : n ≠ p := by
    intro heq
    have hprime : n.Prime := heq.symm ▸ Nat.prime_of_mem_primeFactors hp
    have h2 := (Nat.dvd_prime hprime).mp he.two_dvd
    omega
  have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
  have hm : 0 < n/p-1 := by
    generalize hq : n/p = q at hmul ⊢
    rcases q with _ | (_ | q)
    · simp at hmul
      omega
    · simp at hmul
      exact False.elim (hpne hmul.symm)
    · omega
  rw [← sum_log_divisors hm]
  calc
    _ ≤ ∑ d ∈ (moduli n).filter (fun d => d ∣ n/p-1), Real.log d := by
      apply sum_le_sum
      intro d _
      have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      simpa [weight] using mul_le_mul_of_nonneg_right hmu (Real.log_natCast_nonneg d)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm.ne'⟩
      · intro d _ _
        exact Real.log_natCast_nonneg d

theorem discrepancy_le_cofactor_divisor_bound {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    |filtered n - ordinary n| ≤ ∑ p ∈ n.primeFactors, Real.log p *
      ((((n/p-1).divisors.card : ℝ) * Real.log (n/p-1 : ℕ))/2) :=
  (abs_filtered_sub_ordinary_le_removed hn he).trans (removed_le_cofactor_divisor_bound hn he)

#print axioms GoldbachTail.removed_eq_cofactor_sum
#print axioms GoldbachTail.removed_le_cofactor_divisor_bound
#print axioms GoldbachTail.discrepancy_le_cofactor_divisor_bound

end GoldbachTail
