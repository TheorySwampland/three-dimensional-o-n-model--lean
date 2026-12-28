module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Joint

/-! # Separated positive exponential moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

variable [IsFiniteMeasure ν]

theorem Bounds.factor_mean_le_exp (h : Bounds ν H Hπ C) (hp : ∀ i ∈ V, 0 ≤ p i) :
    (∫ ω, factor H ∅ V p ω ∂ν) ≤
      Real.exp (∑ i ∈ V, p i) * ∫ ω, Real.exp (read H V p ω) ∂ν := by
  rw [← integral_const_mul]
  exact integral_mono ((h.factor_bounded _ _ _).integrable ν)
    (((bounded_exp (h.bounded_read V p)).const_mul _).integrable ν) (h.factor_le_exp hp)

/-- The geometric constant of the joint pin estimate does not depend
on either intensity. The error only involves the unweighted squares. -/
theorem Separated.exp_read_le (hs : Separated ν H V W D) (h : Bounds ν H Hπ C)
    (hp : ∀ i ∈ V, 0 ≤ p i) (hr : ∀ j ∈ W, 0 ≤ r j) :
    (∫ ω, Real.exp (read H V p ω + read H W r ω) ∂ν) ≤
      Real.exp (C^2 * (∑ i ∈ V, p i^2 + ∑ j ∈ W, r j^2)) *
        (D * (∫ ω, Real.exp (read H V p ω) ∂ν) * ∫ ω, Real.exp (read H W r ω) ∂ν) := by
  let a := C^2 * ∑ i ∈ V, p i^2 - ∑ i ∈ V, p i
  let b := C^2 * ∑ j ∈ W, r j^2 - ∑ j ∈ W, r j
  have hu (ω : Ω) : Real.exp (read H V p ω + read H W r ω) ≤
      Real.exp (a+b) * (factor H ∅ V p ω * factor H ∅ W r ω) := by
    rw [Real.exp_add, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (h.exp_le_factor hp ω) (h.exp_le_factor hr ω) (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (h.factor_nonneg ∅ hp ω))
  have hmul := (h.factor_bounded ∅ V p).mul (h.factor_bounded ∅ W r)
  have he := bounded_exp ((h.bounded_read V p).add (h.bounded_read W r))
  refine (integral_mono (he.integrable ν)
    ((hmul.const_mul (Real.exp (a+b))).integrable ν) hu).trans ?_
  rw [integral_const_mul]
  have hd : 0 ≤ D := hs.nonneg
  have hr₀ : 0 ≤ ∫ ω, factor H ∅ W r ω ∂ν := integral_nonneg (h.factor_nonneg ∅ hr)
  have hp₀ : 0 ≤ ∫ ω, Real.exp (read H V p ω) ∂ν := integral_nonneg fun _ => (Real.exp_pos _).le
  have hm := (hs.factor_le h hp hr).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (h.factor_mean_le_exp hp) hd)
      (h.factor_mean_le_exp hr) hr₀ (by positivity))
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans_eq ?_
  rw [show C^2 * (∑ i ∈ V, p i^2 + ∑ j ∈ W, r j^2) =
    (a+b) + ((∑ i ∈ V, p i) + (∑ j ∈ W, r j)) by unfold a b; ring]
  simp only [Real.exp_add]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
