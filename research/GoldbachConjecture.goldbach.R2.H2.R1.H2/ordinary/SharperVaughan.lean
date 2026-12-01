import EffectiveConductorTail

/-! Adapted from turtleizzy's EffectiveConductorTail.lean at ee4cf3ad.
A higher Taylor term lowers the logarithmic threshold of the conductor bound. -/
namespace GoldbachOrdinary
open Finset GoldbachConductor
noncomputable section

lemma exp_dominates {L : ℝ} (hL : 15000 ≤ L) :
    1000000*L^8 ≤ Real.exp (L/10) := by
  have hp : 0 ≤ L := by linarith
  have ht := Real.pow_div_factorial_le_exp (L/10) (by positivity) 24
  norm_num [Nat.factorial] at ht
  have h16 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15000) hL 16
  have hh := mul_le_mul_of_nonneg_right h16 (pow_nonneg hp 8)
  norm_num at hh
  nlinarith [pow_nonneg hp 8]

theorem large_budget {n R : ℕ} (hn : 1000000 < n) (he : Even n)
    (hL : 15000 ≤ Real.log n) (hR : (Real.log n)^8 ≤ R) (hD : R ≤ cutoff n)
    (hA : ∀ t ∈ Icc R (cutoff n), rawMean n t ≤ vaughanBound n t) :
    (∑ r ∈ Ioc R (cutoff n), conductorWeight n (cutoff n) r * primitivePsiMoment n r)
        ≤ (n:ℝ)/500 := by
  let D := cutoff n
  let L := Real.log (n:ℝ)
  let u := Real.exp (L/60)
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLp : 0 < L := by linarith
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hu : 1 ≤ u := Real.one_le_exp (by positivity)
  have hup : 0 < u := by linarith
  have hp60 : u^60 = n := by
    rw [show u^60 = Real.exp (60*(L/60)) from (Real.exp_nat_mul _ 60).symm,
      show 60*(L/60)=L by ring, Real.exp_log hnR]
  have hDpow : (D:ℝ)^5 ≤ (u^24)^5 := by
    calc
      _ ≤ (n:ℝ)^2 := by exact_mod_cast cutoff_fifth hn
      _ = (u^24)^5 := by rw [← hp60]; ring
  have hDu : (D:ℝ) ≤ u^24 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5≠0)).mp hDpow
  have hDsqrt : Real.sqrt D ≤ u^12 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by convert hDu using 1; ring⟩
  have hL8 : 1 ≤ L^8 := one_le_pow₀ hL1
  have hR1 : (1:ℝ) ≤ R := hL8.trans hR
  have hRN : 0 < R := by exact_mod_cast hR1
  have hDD : 0<D := by omega
  have hDnr : (D:ℝ) ≤ n := by exact_mod_cast (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hDR : 0 < (D:ℝ)/R := by exact div_pos (by exact_mod_cast hDD) (by linarith)
  have hlog : Real.log ((D:ℝ)/R) ≤ L := by
    apply Real.log_le_log hDR
    exact (div_le_self (by positivity) hR1).trans hDnr
  have hbig := large_conductor_envelope
    (a:=196*n*L^4) (b:=245*u^50*L^4) (c:=98*u^30*L^4) (e:=294*u^40*L^4)
    (by positivity) (by positivity) (by positivity) hn he hRN hD hA
  have first : L^2/2*(196*n*L^4/R) ≤ n/1000 := by
    have hLL : 15000 ≤ L := hL
    have hL2 : 98000 ≤ L^2 := by nlinarith [sq_nonneg (L-500)]
    have hd : 98000*L^6 ≤ (R:ℝ) := calc
      _ ≤ L^8 := by nlinarith [mul_le_mul_of_nonneg_right hL2 (pow_nonneg hLp.le 6)]
      _ ≤ _ := hR
    have h := mul_le_mul_of_nonneg_left hd hnR.le
    field_simp [show (R:ℝ)≠0 by positivity]
    nlinarith
  have h50 : u^50 ≤ u^54 := pow_le_pow_right₀ hu (by decide)
  have h52 : u^52 ≤ u^54 := pow_le_pow_right₀ hu (by decide)
  have h4 : L^4 ≤ L^5 := pow_le_pow_right₀ hL1 (by decide)
  have h60 : 1000000 * L^7 ≤ u^6 := calc
    _ ≤ 1000000*L^8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by decide : 7≤8)) (by norm_num)
    _ ≤ Real.exp (L/10) := exp_dominates hL
    _ = u^6 := by rw [← Real.exp_nat_mul]; congr 1; ring
  have small : L^2/2*(2000*u^54*L^5) ≤ n/1000 := by
    rw [← hp60]
    nlinarith [mul_le_mul_of_nonneg_left h60 (pow_nonneg hup.le 54)]
  have second : (245*u^50*L^4)*(1+Real.log ((D:ℝ)/R)) ≤ 490*u^54*L^5 := calc
    _ ≤ (245*u^54*L^4)*(2*L) := by
      calc
        _ ≤ (245*u^50*L^4)*(2*L) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by gcongr
    _ = _ := by ring
  have third : (98*u^30*L^4)*(2*(D:ℝ)-R) ≤ 196*u^54*L^5 := calc
    _ ≤ (98*u^30*L^4)*(2*u^24) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [show (0:ℝ)≤R by positivity]
    _ = 196*u^54*L^4 := by ring
    _ ≤ _ := by gcongr
  have fourth : (294*u^40*L^4)*(3*Real.sqrt D-2*Real.sqrt R) ≤ 882*u^54*L^5 := calc
    _ ≤ (294*u^40*L^4)*(3*u^12) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith [Real.sqrt_nonneg (R:ℝ)]
    _ = 882*u^52*L^4 := by ring
    _ ≤ _ := by gcongr
  refine hbig.trans ?_
  change L^2/2 * (_ + _ + _ + _) ≤ _
  have hrest : (245*u^50*L^4)*(1+Real.log ((D:ℝ)/R)) + (98*u^30*L^4)*(2*(D:ℝ)-R) +
      (294*u^40*L^4)*(3*Real.sqrt D-2*Real.sqrt R) ≤ 2000*u^54*L^5 := by
    linarith [show 0 ≤ u^54*L^5 by positivity]
  have hh := mul_le_mul_of_nonneg_left hrest (by positivity : 0 ≤ L^2/2)
  linarith

#print axioms large_budget
end
end GoldbachOrdinary
