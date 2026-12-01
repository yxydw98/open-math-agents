import ExceptionalFamily

/-! Interfaces for Bordignon's uncentered sum and the principal character.
The references and the translation of their hypotheses are in README.md. -/
namespace GoldbachOrdinary
open Finset GoldbachConductor
noncomputable section

theorem log_range {L : ℝ} (hL : 15000≤L) :
    9.6 ≤ Real.log L ∧ 155*(Real.log L)^2 ≤ L := by
  have hb : Real.log (15000:ℝ) = 3*Real.log 2 + Real.log 3 + 4*Real.log 5 := by
    rw [show (15000:ℝ)= (2^3*3)*5^4 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have lo : 9.6 ≤ Real.log (15000:ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  have hi : Real.log (15000:ℝ) ≤ 9.7 := by
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have he := (Real.le_log_iff_exp_le (show (0:ℝ)<15000 by norm_num)).mp
    (show 2 ≤ Real.log (15000:ℝ) by linarith)
  have hm := Real.log_div_sqrt_antitoneOn he (he.trans hL) hL
  have h122 : (122:ℝ) ≤ Real.sqrt 15000 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hLP : 0<L := by linarith
  have hlog := lo.trans (Real.log_le_log (by norm_num) hL)
  refine ⟨hlog, ?_⟩
  have hfrac : Real.log L / Real.sqrt L ≤ 2/25 := by
    refine hm.trans ?_
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))).mpr
    linarith
  have hroot := (div_le_iff₀ (Real.sqrt_pos.mpr hLP)).mp hfrac
  have hs := pow_le_pow_left₀ (show 0≤Real.log L by linarith) hroot 2
  nlinarith [Real.sq_sqrt hLP.le, sq_nonneg (Real.log L)]

theorem remote_zero {L β : ℝ} (hL : 15000≤L) (hβ : 1/2≤β)
    (hgap : 1 ≤ (1-β)*(37*Real.log L)) :
    Real.exp (-(1-β)*L)/β ≤ 1/L^4 := by
  have hl := (log_range hL).1
  have hsq := (log_range hL).2
  have hLP : 0<L := by linarith
  have hlp : 0<Real.log L := by linarith
  have hd : 0≤1-β := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h.le (show 0≤37*Real.log L by positivity)]
  have harg : 4*Real.log L + Real.log 2 ≤ (1-β)*L := by
    have h := mul_le_mul_of_nonneg_right hgap hlp.le
    have h' := mul_le_mul_of_nonneg_left hsq hd
    nlinarith [Real.log_two_lt_d9]
  have hpow : Real.exp (4*Real.log L + Real.log 2) = L^4*2 := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2),
      show Real.exp (4*Real.log L) = (Real.exp (Real.log L))^4 from Real.exp_nat_mul _ 4,
      Real.exp_log hLP]
  have hh := Real.exp_le_exp.mpr harg
  rw [hpow] at hh
  rw [show -(1-β)*L = -((1-β)*L) by ring, Real.exp_neg]
  have hβp : 0<β := by linarith
  apply (div_le_div_iff₀ hβp (pow_pos hLP 4)).mpr
  rw [inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right hβ (Real.exp_pos ((1-β)*L)).le]

theorem polynomial_cost {L : ℝ} (hL : 15000 ≤ L) : 2*L^14 ≤ Real.exp L := by
  have hp : 0≤L := by linarith
  have ht := Real.pow_div_factorial_le_exp L hp 18
  norm_num [Nat.factorial] at ht
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15000) hL 4
  have hh := mul_le_mul_of_nonneg_right h4 (pow_nonneg hp 14)
  norm_num at hh
  nlinarith [pow_nonneg hp 14]

/-- The principal character must be centered even though the published sum
is uncentered. Discarding imprimitive centered terms only decreases the sum. -/
theorem primitive_of_uncentered {n r : ℕ} {a E : ℝ}
    (hraw : (∑ χ : DirichletCharacter ℂ r, ‖psiTwist n χ‖) ≤ n+2*a+E)
    (hp : ‖psiTwist n (1 : DirichletCharacter ℂ r) - (n:ℂ)‖ ≤ 4*a) :
    primitivePsiMoment n r ≤ 10*a+E := by
  classical
  let χ₀ : DirichletCharacter ℂ r := 1
  have hnp : ‖(n:ℂ)‖ ≤ ‖psiTwist n χ₀‖ + ‖psiTwist n χ₀ - (n:ℂ)‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (psiTwist n χ₀) (psiTwist n χ₀ - (n:ℂ))
  rw [Complex.norm_natCast] at hnp
  have center : (∑ χ : DirichletCharacter ℂ r, psiMoment n χ) =
      (∑ χ : DirichletCharacter ℂ r, ‖psiTwist n χ‖) - ‖psiTwist n χ₀‖ +
        ‖psiTwist n χ₀ - (n:ℂ)‖ := by
    rw [← sum_erase_add univ (psiMoment n) (mem_univ χ₀),
      ← sum_erase_add univ (fun χ => ‖psiTwist n χ‖) (mem_univ χ₀)]
    have hs : (∑ χ ∈ univ.erase χ₀, psiMoment n χ) = ∑ χ ∈ univ.erase χ₀, ‖psiTwist n χ‖ := by
      apply sum_congr rfl
      intro χ hχ
      simp [psiMoment, (mem_erase.mp hχ).1, χ₀] at *
    rw [hs]
    simp [psiMoment, χ₀]
  have sub : primitivePsiMoment n r ≤ ∑ χ : DirichletCharacter ℂ r, psiMoment n χ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; apply norm_nonneg)
  rw [center] at sub
  change ‖psiTwist n χ₀ - (n:ℂ)‖ ≤ 4*a at hp
  linarith

/-- The ordinary target follows from two estimates for each small modulus
and the raw primitive mean-value bound on the remaining conductors. -/
theorem ordinary_from_literature {n f : ℕ} (he : Even n) (hL : 15000 ≤ Real.log n)
    (hf : 10000000000 ≤ f)
    (hraw : ∀ r ∈ Icc 1 (min ⌈(Real.log n)^8⌉₊ (cutoff n)),
      (∑ χ : DirichletCharacter ℂ r, ‖psiTwist n χ‖) ≤
        n + 2*((n:ℝ)/(Real.log n)^4) + exceptionalTerm n f r)
    (hp : ∀ r ∈ Icc 1 (min ⌈(Real.log n)^8⌉₊ (cutoff n)),
      ‖psiTwist n (1 : DirichletCharacter ℂ r) - (n:ℂ)‖ ≤ 4*((n:ℝ)/(Real.log n)^4))
    (hv : ∀ t ∈ Icc ⌈(Real.log n)^8⌉₊ (cutoff n), rawMean n t ≤ vaughanBound n t) :
    GoldbachTail.ordinary n ≤ 37*(n:ℝ)/250 := by
  have hl : 1≤Real.log n := by linarith
  have hcap := Nat.ceil_lt_add_one (pow_nonneg (by linarith : 0≤Real.log n) 8)
  have h1 : 1 ≤ (Real.log n)^8 := one_le_pow₀ hl
  apply effective_ordinary he hL (exceptionalTerm n f)
  · intro r hr
    simpa only [mul_div_assoc] using primitive_of_uncentered (hraw r hr) (hp r hr)
  · apply exceptional_budget (million_lt_of_log hL) he hl hf
    linarith
  · exact hv

end
end GoldbachOrdinary

#print axioms GoldbachOrdinary.log_range
#print axioms GoldbachOrdinary.remote_zero
#print axioms GoldbachOrdinary.polynomial_cost
#print axioms GoldbachOrdinary.ordinary_from_literature
