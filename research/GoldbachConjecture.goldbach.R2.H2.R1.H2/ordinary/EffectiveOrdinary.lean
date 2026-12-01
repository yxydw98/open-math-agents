import SharperVaughan
import TailComparison

/-! Effective tail of the ordinary Goldbach progression error. The two
character estimates in the final theorem are explicit literature inputs. -/
namespace GoldbachOrdinary
open Finset GoldbachConductor
noncomputable section

theorem ordinary_eq_corrected (n : ℕ) :
    GoldbachTail.ordinary n = correctedError n 1 0 := by
  simp [GoldbachTail.ordinary, GoldbachTail.moduli, GoldbachTail.weight,
    GoldbachTail.cutoff, correctedError, discrepancy, cutoff]

theorem million_lt_of_log {n : ℕ} (hL : 15000 ≤ Real.log n) : 1000000 < n := by
  by_contra! hh
  by_cases hz : n = 0
  · norm_num [hz] at hL
  have hpow : (n:ℝ) ≤ 2^20 := by norm_num; exact_mod_cast (by omega : n ≤ 1048576)
  have hm := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) hpow
  rw [Real.log_pow] at hm
  norm_num at hm
  linarith [Real.log_two_lt_d9]

private theorem small_budget {n R : ℕ} (hn : 1000000 < n) (he : Even n)
    (hL : 15000 ≤ Real.log n)
    (E : ℕ → ℝ) (hs : ∀ r ∈ Icc 1 (min R (cutoff n)),
      primitivePsiMoment n r ≤ 10 * n / (Real.log n)^4 + E r) :
    (∑ r ∈ Icc 1 (min R (cutoff n)), conductorWeight n (cutoff n) r *
      primitivePsiMoment n r) ≤ (n : ℝ)/1000 +
      ∑ r ∈ Icc 1 (min R (cutoff n)), conductorWeight n (cutoff n) r * E r := by
  let L := Real.log (n : ℝ)
  let S := Icc 1 (min R (cutoff n))
  have hL' : 15000 ≤ L := hL
  have hp : 0 < L := by linarith
  have hDn : cutoff n ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hsub : S ⊆ Icc 1 n := by
    intro r hr
    exact mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans ((min_le_right ..).trans hDn)⟩
  have hh : (∑ r ∈ S, (r : ℝ)⁻¹) ≤ 1 + L := by
    calc
      _ ≤ ∑ r ∈ Icc 1 n, (r : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ 1 + L := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
          harmonic_le_one_add_log n
  have hc : 0 ≤ (L^2/2) * (10*n/L^4) := by positivity
  have hregular : (∑ r ∈ S, conductorWeight n (cutoff n) r * (10*n/L^4)) ≤ (n:ℝ)/1000 := by
    calc
      _ ≤ ∑ r ∈ S, (L^2/2 * (10*n/L^4)) * (r : ℝ)⁻¹ := by
        apply sum_le_sum
        intro r hr
        have hrp : 0 < (r : ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
        have hw := conductor_weight_at_cutoff hn he r
        push_cast at hw
        have hw' : conductorWeight n (cutoff n) r ≤ L^2/(2*r) := by
          apply (le_div_iff₀ (by positivity)).mpr
          exact hw
        calc
          _ ≤ (L^2/(2*r)) * (10*n/L^4) := mul_le_mul_of_nonneg_right hw' (by positivity)
          _ = _ := by field_simp
      _ = (L^2/2 * (10*n/L^4)) * ∑ r ∈ S, (r : ℝ)⁻¹ := (mul_sum ..).symm
      _ ≤ (L^2/2 * (10*n/L^4)) * (1 + L) := mul_le_mul_of_nonneg_left hh hc
      _ ≤ (n : ℝ)/1000 := by
        have h1 : 5000 * (1+L) ≤ L^2 := by nlinarith [mul_nonneg (show 0 ≤ L-15000 by linarith) hp.le]
        have ha : (L^2/2 * (10*n/L^4)) * (1+L) = (5*(1+L)/L^2)*n := by field_simp; ring
        rw [ha]
        have h2 : 5*(1+L)/L^2 ≤ 1/1000 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
        linarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ ∑ r ∈ S, conductorWeight n (cutoff n) r * (10*n/L^4 + E r) := by
      apply sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (hs r hr) (conductor_weight_nonneg ..)
    _ ≤ _ := by simp_rw [mul_add, sum_add_distrib]; exact add_le_add hregular le_rfl

private theorem prime_power_budget {n : ℕ} (hn : 1000000 < n) (hL : 15000 ≤ Real.log n) :
    (∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log d) * (Chebyshev.psi n - Chebyshev.theta n)
      ≤ (n : ℝ)/1000 := by
  let D := cutoff n
  let L := Real.log (n : ℝ)
  let u := Real.exp (L/10)
  have hL' : 15000 ≤ L := hL
  have hp : 0 < L := by linarith
  have hup : 0 < u := Real.exp_pos _
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0<n)
  have hu10 : u^10 = n := by
    rw [show u^10 = Real.exp (10*(L/10)) from (Real.exp_nat_mul _ 10).symm,
      show 10*(L/10)=L by ring, Real.exp_log hnR]
  have hDpow : (D:ℝ)^5 ≤ (u^4)^5 := calc
    _ ≤ (n:ℝ)^2 := by exact_mod_cast cutoff_fifth hn
    _ = _ := by rw [← hu10]; ring
  have hDu : (D:ℝ) ≤ u^4 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5≠0)).mp hDpow
  have hns : Real.sqrt (n : ℝ) ≤ u^5 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [← hu10]; ring_nf; rfl⟩
  have hDn : D ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  let S := (Icc 1 D).filter (fun d => d.Coprime n)
  have hweight : (∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log d) ≤ (D:ℝ)*L := by
    calc
      _ ≤ ∑ _d ∈ S, L := by
        apply sum_le_sum
        intro d hd
        have hd' := mem_Icc.mp (mem_filter.mp hd).1
        have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
        exact (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hmu).trans
          (Real.log_le_log (by exact_mod_cast hd'.1) (by exact_mod_cast hd'.2.trans hDn))
      _ ≤ (D:ℝ)*L := by
        have hc : S.card ≤ D := by
          simpa using (card_le_card (filter_subset (fun d : ℕ => d.Coprime n) (Icc 1 D)))
        simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ D by exact_mod_cast hc) hp.le
  have hpsi := Chebyshev.psi_sub_theta_le (show 1 ≤ (n : ℝ) by exact_mod_cast (by omega : 1≤n))
  have hexp : 2000*L^2 ≤ u := by
    have h₁ : (1:ℝ) ≤ L := by linarith
    calc
      _ ≤ 1000000*L^8 := by
        have hh := pow_le_pow_right₀ h₁ (by decide : 2≤8)
        nlinarith [sq_nonneg L]
      _ ≤ _ := exp_dominates hL

  calc
    _ ≤ ((D:ℝ)*L) * (2*Real.sqrt n*L) :=
      mul_le_mul hweight hpsi (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (by positivity)
    _ ≤ (u^4*L)*(2*u^5*L) := by gcongr
    _ ≤ (n:ℝ)/1000 := by
      rw [← hu10]
      nlinarith [mul_le_mul_of_nonneg_right hexp (pow_nonneg hup.le 9)]

/-- One possible exceptional family can be carried through the exact sum. -/
theorem effective_ordinary {n : ℕ} (he : Even n) (hL : 15000 ≤ Real.log n) (E : ℕ → ℝ)
    (hs : ∀ r ∈ Icc 1 (min ⌈(Real.log n)^8⌉₊ (cutoff n)),
      primitivePsiMoment n r ≤ 10*n/(Real.log n)^4 + E r)
    (hE : (∑ r ∈ Icc 1 (min ⌈(Real.log n)^8⌉₊ (cutoff n)),
      conductorWeight n (cutoff n) r * E r) ≤ 7*(n:ℝ)/50)
    (hv : ∀ t ∈ Icc ⌈(Real.log n)^8⌉₊ (cutoff n), rawMean n t ≤ vaughanBound n t) :
    GoldbachTail.ordinary n ≤ 37*(n : ℝ)/250 := by
  let R := ⌈(Real.log n)^8⌉₊
  have hn := million_lt_of_log hL
  let F := fun r => conductorWeight n (cutoff n) r * primitivePsiMoment n r
  have hsmall := (small_budget (R := R) hn he hL E hs).trans
    (add_le_add (le_refl ((n:ℝ)/1000)) hE)
  have hall : (∑ r ∈ Icc 1 (cutoff n), F r) ≤ (n:ℝ)/1000 + 7*n/50 + n/500 := by
    by_cases hD : R ≤ cutoff n
    · rw [min_eq_left hD] at hsmall
      have hlarge := large_budget hn he hL (Nat.le_ceil _) hD hv
      have split : Icc 1 (cutoff n) = Icc 1 R ∪ Ioc R (cutoff n) := by
        ext r
        simp only [mem_Icc, mem_union, mem_Ioc]
        have hR : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.ceil_pos.mpr
          (pow_pos (by linarith : 0 < Real.log n) 8)))
        omega
      rw [split, sum_union (by
        apply disjoint_left.mpr
        intro r h₁ h₂
        exact (not_lt_of_ge (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1)]
      exact add_le_add hsmall hlarge
    · rw [min_eq_right (by omega : cutoff n ≤ R)] at hsmall
      exact le_trans hsmall (le_add_of_nonneg_right (by positivity))
  rw [ordinary_eq_corrected]
  linarith [ordinary_le_primitive_moments n, imprimitive_cost_bound hn he,
    weighted_prime_to_psi n (cutoff n), prime_power_budget hn hL]

end
end GoldbachOrdinary

#print axioms GoldbachOrdinary.effective_ordinary
