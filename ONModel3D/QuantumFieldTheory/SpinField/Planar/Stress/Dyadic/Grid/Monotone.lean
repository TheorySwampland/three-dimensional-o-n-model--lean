module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-! # Common exponential controls under domination -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}
    {a a' B B' : ℝ} {X Y : Ω → ℝ}

theorem Controlled.of_abs_le (hX : Controlled ν a B X)
    (ha : 0 ≤ a') (ha' : a' ≤ a) (hB : B ≤ B')
    (hY : Measurable Y) (h : ∀ ω, |Y ω| ≤ |X ω|) :
    Controlled ν a' B' Y := by
  have hs (ω) : (Y ω)^2 ≤ (X ω)^2 := sq_le_sq.mpr (h ω)
  have he (ω) : Real.exp (a' * (Y ω)^2) ≤ Real.exp (a * (X ω)^2) :=
    Real.exp_le_exp.mpr (mul_le_mul ha' (hs ω) (sq_nonneg _) (ha.trans ha'))
  have hi := hX.integrable_sq.mono_nonneg (f := fun ω => Y ω ^ 2)
    (hY.pow_const _).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _) (.of_forall hs)
  have hj := hX.integrable_exp.mono_nonneg (f := fun ω => Real.exp (a' * Y ω ^ 2))
    ((measurable_const.mul (hY.pow_const _)).exp).aestronglyMeasurable
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall he)
  exact ⟨hY, hi, (integral_mono hi hX.integrable_sq hs).trans (hX.sq.trans hB), hj,
    (integral_mono hj hX.integrable_exp he).trans (hX.exp.trans hB)⟩

theorem Controlled.weaken (hX : Controlled ν a B X)
    (ha : 0 ≤ a') (ha' : a' ≤ a) (hB : B ≤ B') : Controlled ν a' B' X :=
  hX.of_abs_le ha ha' hB hX.measurable (fun _ => le_rfl)

theorem Controlled.smul_le {c d : ℝ} (hX : Controlled ν a B (d • X))
    (ha : 0 ≤ a) (hc : |c| ≤ |d|) : Controlled ν a B (c • X) := by
  by_cases hd : d = 0
  · rw [hd, abs_zero, abs_nonpos_iff] at hc
    rwa [hc, ← hd]
  have hm : Measurable X := by
    have he := hX.measurable.const_smul d⁻¹
    rwa [inv_smul_smul₀ hd] at he
  refine hX.of_abs_le ha le_rfl le_rfl (hm.const_smul c) fun ω => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

theorem controlled_zero (ν : ProbabilityMeasure Ω) (a : ℝ) (hB : 1 ≤ B) :
    Controlled ν a B 0 := by
  refine ⟨measurable_const, ?_, ?_, ?_, ?_⟩ <;>
    simp [probReal_univ, hB, zero_le_one.trans hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
