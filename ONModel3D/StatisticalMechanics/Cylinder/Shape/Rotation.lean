module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Moment
import Mathlib.Tactic

/-! Rotational averaging of a real homogeneous source on any finite periodic graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]

omit [AddCommGroup T] in
theorem torusMean_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (σ : PeriodicConfig N T) :
    torusMean (fun x => rotateSpin U (σ x)) = U (torusMean σ) := by
  rw [torusMean, torusMean, map_smul, map_sum]
  rfl

theorem integral_turned (β : ℝ) (q : Site →+ T) (e : Spin N) (H : ℝ) (f : ℝ → ℝ) :
    (∫ σ, f ‖torusMean σ‖ * Real.exp (H * ⟪e.val, torusMean σ⟫_ℝ) ∂(torusLaw N β q).toMeasure) =
      ∫ σ, f ‖torusMean σ‖ * Real.exp (H * torusMean σ 0) ∂(torusLaw N β q).toMeasure := by
  let U := Vacuum.orthogonal (Frame.pick e)
  have he : U (Direction.north N).val = e.val :=
    congrArg Subtype.val (Frame.pick_spec e)
  rw [← Charge.integral_torusLaw_rotate β q U]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [torusMean_rotate, U.norm_map, ← he, U.inner_map_map]
  simp [Direction.north, EuclideanSpace.inner_single_left]

theorem integral_radial (N : ℕ+) (β : ℝ) (q : Site →+ T) (H : ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ σ, f ‖torusMean σ‖ * Real.exp (H * torusMean σ 0) ∂(torusLaw N β q).toMeasure) =
      ∫ σ, f ‖torusMean σ‖ * Phi N (H * ‖torusMean σ‖) ∂(torusLaw N β q).toMeasure := by
  let F (e : Spin N) (σ : PeriodicConfig N T) :=
    f ‖torusMean σ‖ * Real.exp (H * ⟪e.val, torusMean σ⟫_ℝ)
  have hm := (continuous_torusMean N T).comp
    (continuous_snd (X := Spin N) (Y := PeriodicConfig N T))
  have hc : Continuous (Function.uncurry F) := (hf.comp hm.norm).mul
    (continuous_const.mul ((continuous_subtypeVal.comp continuous_fst).inner hm)).rexp
  have hi : Integrable (Function.uncurry F) ((sphereLaw N).prod (torusLaw N β q).toMeasure) :=
    FixedCenter.Large.Charge.integrable_of_continuous _ hc
  have h := integral_integral_swap hi
  simp only [F, integral_turned, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_spin] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
