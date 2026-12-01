import EffectiveOrdinary
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! The contribution of all multiples of a possible exceptional conductor. -/
namespace GoldbachOrdinary
open Finset GoldbachConductor
noncomputable section

private lemma log_ten_billion :
    23 ≤ Real.log (10000000000 : ℝ) ∧ Real.log (10000000000 : ℝ) ≤ 24 := by
  rw [show (10000000000:ℝ) = (2*5)^10 by norm_num,
    Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]
  norm_num
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_five_gt_d9,
    Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma polynomial_exp {t : ℝ} (ht : 0 < t) :
    t^2 * Real.exp (-t) ≤ 3/5 ∧ t^3 * Real.exp (-t) ≤ 3/2 := by
  have bound (k : ℕ) (hk : 0 < k) :
      t^k * Real.exp (-t) ≤ ((k:ℝ)/Real.exp 1)^k := by
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have h := Real.add_one_le_exp (t/k-1)
    have ht' : t/k ≤ Real.exp (t/k-1) := by linarith
    have hp := pow_le_pow_left₀ (by positivity : 0≤t/(k:ℝ)) ht' k
    rw [← Real.exp_nat_mul, show (k:ℝ)*(t/k-1) = t-k by field_simp, Real.exp_sub] at hp
    have hek : Real.exp (k:ℝ) = (Real.exp 1)^k := by simp
    rw [hek, div_pow] at hp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_pow]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos (Real.exp_pos _) _)).mpr
    have hpp := (div_le_div_iff₀ (pow_pos hk' _) (pow_pos (Real.exp_pos _) _)).mp hp
    linarith
  have h8 : (8/3:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  constructor
  · refine (bound 2 (by decide)).trans ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) h8 2]
  · refine (bound 3 (by decide)).trans ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤8/3) h8 3]

/-- Uniform real-variable bound after summing over all multiples of f. -/
theorem exceptional_scalar {L f R : ℝ} (hL : 1 ≤ L) (hf : 10000000000 ≤ f)
    (hfR : f ≤ R) (hR : R ≤ 2*L^8) :
    (L^2/(2*f)) * (1 + Real.log (R/f)) * (10/9) *
      Real.exp (-(3*L/(1000*Real.log f))) ≤ 7/50 := by
  let u := Real.log f
  let t := 3*L/(1000*u)
  have hf0 : 0 < f := by linarith
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  have h23 : 23 ≤ u := log_ten_billion.1.trans (Real.log_le_log (by norm_num) hf)
  have hup : 0 < u := by linarith
  have htp : 0 < t := by dsimp [t]; positivity
  have he2 : Real.exp 2 ≤ (10000000000:ℝ) :=
    (Real.le_log_iff_exp_le (by norm_num)).mp (by linarith [log_ten_billion.1])
  have hmono := Real.log_div_sqrt_antitoneOn he2 (he2.trans hf) hf
  have hsA : Real.sqrt (10000000000 : ℝ) = 100000 := by
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  change u / Real.sqrt f ≤ Real.log (10000000000:ℝ) / Real.sqrt 10000000000 at hmono
  rw [hsA] at hmono
  have hfrac : u / Real.sqrt f ≤ 24/100000 := by linarith [log_ten_billion.2]
  have hfraction : u^2/f ≤ 576/10000000000 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤u/Real.sqrt f) hfrac 2
    rw [div_pow, Real.sq_sqrt hf0.le] at hh
    norm_num at hh ⊢
    exact hh
  have h9 : Real.log (23000/3 : ℝ) ≤ 9 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 271/100)
      (show (271/100:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 9
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hlogL : Real.log L ≤ 7 + u/23 + t := by
    have hid : L = ((23000/3)*(u/23))*t := by dsimp [t]; field_simp; ring
    calc
      Real.log L = Real.log (23000/3:ℝ) + Real.log (u/23) + Real.log t := by
        conv_lhs => rw [hid]
        rw [Real.log_mul (by positivity) htp.ne', Real.log_mul (by positivity) (by positivity)]
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show 0<u/23 by positivity),
                             Real.log_le_sub_one_of_pos htp]
  have hlogR := Real.log_le_log hRp hR
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlogR
  norm_num at hlogR
  have hH : 1+Real.log (R/f) ≤ 43+8*t := by
    rw [Real.log_div hRp.ne' hf0.ne']
    change 1+(Real.log R-u) ≤ _
    linarith only [hlogL, hlogR, h23, Real.log_two_lt_d9]
  have hfac : 0 ≤ u^2/f := by positivity
  have hmain : t^2 * Real.exp (-t) * (1+Real.log (R/f)) ≤ 189/5 := by
    calc
      _ ≤ t^2 * Real.exp (-t) * (43+8*t) := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ _ := by nlinarith [(polynomial_exp htp).1, (polynomial_exp htp).2]
  have hx : (L^2/(2*f)) * (1+Real.log (R/f)) * (10/9) * Real.exp (-t) =
      (5/9)*(1000/3)^2 * (u^2/f) * (t^2*Real.exp (-t)*(1+Real.log (R/f))) := by
    dsimp [t]
    field_simp
    ring
  change _ * Real.exp (-t) ≤ _
  rw [hx]
  calc
    _ ≤ (5/9)*(1000/3)^2 * (u^2/f) * (189/5) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ (5/9)*(1000/3)^2 * (576/10000000000) * (189/5) := by gcongr
    _ ≤ _ := by norm_num

private theorem reciprocal_multiples {R f : ℕ} (hf : 0<f) (hfR : f≤R) (S : Finset ℕ)
    (hs : ∀ r ∈ S, 0<r ∧ r≤R ∧ f ∣ r) :
    (∑ r ∈ S, (r:ℝ)⁻¹) ≤ (1+Real.log ((R:ℝ)/f))/f := by
  classical
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have inj : Set.InjOn (fun r : ℕ => r/f) (↑S) := by
    intro r hr s hs' he
    exact (Nat.div_mul_cancel (hs r hr).2.2).symm.trans
      ((congrArg (fun k => k*f) he).trans (Nat.div_mul_cancel (hs s hs').2.2))
  have sub : S.image (fun r => r/f) ⊆ Icc 1 (R/f) := by
    intro k hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (hs r hr).2.2) (hs r hr).1,
      Nat.div_le_div_right (hs r hr).2.1⟩
  have hpos : (0:ℝ) < ((R/f : ℕ):ℝ) := by exact_mod_cast Nat.div_pos hfR hf
  calc
    _ = (∑ k ∈ S.image (fun r => r/f), (k:ℝ)⁻¹)/f := by
      rw [sum_image inj, sum_div]
      apply sum_congr rfl
      intro r hr
      have h := congrArg (fun k : ℕ => (k:ℝ)) (Nat.div_mul_cancel (hs r hr).2.2)
      push_cast at h
      conv_lhs => rw [← h]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ (∑ k ∈ Icc 1 (R/f), (k:ℝ)⁻¹)/f := by
      exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)) hf'.le
    _ ≤ (1+Real.log ((R/f : ℕ):ℝ))/f := by
      apply div_le_div_of_nonneg_right _ hf'.le
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log (R/f)
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (Real.log_le_log hpos Nat.cast_div_le)) hf'.le

def exceptionalTerm (n f r : ℕ) : ℝ :=
  if f ∣ r then (10/9)*(n:ℝ)*Real.exp (-(3*Real.log n/(1000*Real.log f))) else 0

theorem exceptional_budget {n R f : ℕ} (hn : 1000000<n) (he : Even n) (hL : 1≤Real.log n)
    (hf : 10000000000≤f) (hR : (R:ℝ) ≤ 2*(Real.log n)^8) :
    (∑ r ∈ Icc 1 (min R (cutoff n)), conductorWeight n (cutoff n) r * exceptionalTerm n f r)
      ≤ 7*(n:ℝ)/50 := by
  classical
  let L := Real.log (n:ℝ)
  let S := (Icc 1 (min R (cutoff n))).filter (fun r => f ∣ r)
  let b := (10/9)*(n:ℝ)*Real.exp (-(3*L/(1000*Real.log f)))
  have hb : 0≤b := by dsimp [b]; positivity
  have hs : ∀ r ∈ S, 0<r ∧ r≤R ∧ f ∣ r := by
    intro r hr
    obtain ⟨hi,hd⟩ := mem_filter.mp hr
    exact ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (min_le_left ..), hd⟩
  have eq : (∑ r ∈ Icc 1 (min R (cutoff n)), conductorWeight n (cutoff n) r * exceptionalTerm n f r)
      = (∑ r ∈ S, conductorWeight n (cutoff n) r) * b := by
    rw [sum_mul]
    simp [S, b, L, exceptionalTerm, sum_filter, mul_ite]
  rw [eq]
  by_cases hfR : f≤R
  · have hrp : (0:ℝ)<f := by exact_mod_cast (by omega : 0<f)
    have hw : (∑ r ∈ S, conductorWeight n (cutoff n) r) ≤ (L^2/(2*f)) * (1+Real.log ((R:ℝ)/f)) := by
      calc
        _ ≤ ∑ r ∈ S, L^2/2 * (r:ℝ)⁻¹ := by
          apply sum_le_sum
          intro r hr
          have hp : (0:ℝ)<r := by exact_mod_cast (hs r hr).1
          have h := conductor_weight_at_cutoff hn he r
          push_cast at h
          rw [← div_eq_mul_inv, le_div_iff₀ hp]
          change conductorWeight n (cutoff n) r * _ ≤ L^2 at h
          linarith
        _ = (L^2/2)*(∑ r ∈ S, (r:ℝ)⁻¹) := (mul_sum ..).symm
        _ ≤ (L^2/2)*((1+Real.log ((R:ℝ)/f))/f) :=
          mul_le_mul_of_nonneg_left (reciprocal_multiples (by omega) hfR S hs) (by positivity)
        _ = _ := by ring
    have hsc := exceptional_scalar hL (show 10000000000 ≤ (f:ℝ) by exact_mod_cast hf)
      (show (f:ℝ)≤R by exact_mod_cast hfR) hR
    have hmul := mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg (α := ℝ) n)
    exact (mul_le_mul_of_nonneg_right hw hb).trans (by dsimp [b, L]; linarith)
  · have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro r hr
      exact hfR ((Nat.le_of_dvd (hs r hr).1 (hs r hr).2.2).trans (hs r hr).2.1)
    rw [hS, sum_empty, zero_mul]
    positivity

end
end GoldbachOrdinary

#print axioms GoldbachOrdinary.exceptional_budget
