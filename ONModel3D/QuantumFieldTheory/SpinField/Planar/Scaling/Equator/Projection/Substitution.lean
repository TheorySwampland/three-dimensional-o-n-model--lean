module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Jacobian
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Ring

/-!
# Change of variables for an inverted magnetic window

Both branches map the same conull set onto itself. The change of
variables leaves precisely the scalar magnetic power at the source.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion

open Critical QFTInfra.Foundation MeasureTheory Set
open UniqueCFT.Diamond (minkowski)

variable (past : Bool) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem substitute (A : Point 2 → E) :
    (∫ y, A y) = ∫ x, (|minkowski x x|⁻¹ ^ 3) • A (point past x) := by
  let U := {x : Point 2 | minkowski x x ≠ 0}
  have hm : MeasurableSet U := by
    have hc : Continuous (fun x => minkowski x x) := by unfold minkowski; fun_prop
    exact (isClosed_eq hc continuous_const).measurableSet.compl
  have hi : InjOn (point past) U := by
    intro x hx y hy he
    rw [← twice past hx, he, twice past hy]
  have hr : point past '' U = U := by
    have h : MapsTo (point past) U U := by
      intro x hx
      change minkowski (point past x) (point past x) ≠ 0
      rw [point_interval]
      exact inv_ne_zero hx
    exact Set.Subset.antisymm h.image_subset (fun x hx => ⟨_, h hx, twice past hx⟩)
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (f' := fderiv ℝ (point past)) (fun _ hx => (differentiable past hx).hasFDerivWithinAt) hi A
  rw [hr, Measure.restrict_eq_self_of_ae_mem (s := U) Band.away] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [Band.away] with x hx
  rw [jacobian past hx]

variable {f : RealTest} (Δ : ℝ) (hf : Inside region f)
    (h : ∀ x ∈ tsupport ⇑f, minkowski x x ≠ 0)

theorem window_factor {x : Point 2} (hx : minkowski x x ≠ 0) :
    |minkowski x x|⁻¹ ^ 3 * window past Δ hf h (point past x) =
      |minkowski x x| ^ (-Δ) * f x := by
  rw [window_apply, twice past hx, point_interval, abs_inv,
    Real.inv_rpow (abs_nonneg _), ← mul_assoc, inv_pow, ← mul_inv,
    Real.rpow_neg (abs_nonneg _)]
  have hr : |minkowski x x| ^ (3 : ℕ) * |minkowski x x| ^ (Δ - 3) =
      |minkowski x x| ^ Δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (abs_pos.mpr hx),
      show ((3 : ℕ) : ℝ) + (Δ - 3) = Δ by norm_num]
  rw [hr]

theorem window_integral (A : Point 2 → E) :
    (∫ y, window past Δ hf h y • A y) =
      ∫ x, (|minkowski x x| ^ (-Δ) * f x) • A (point past x) := by
  rw [substitute past (fun y => window past Δ hf h y • A y)]
  refine integral_congr_ae ?_
  filter_upwards [Band.away] with x hx
  rw [smul_smul, window_factor past Δ hf h hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
end
