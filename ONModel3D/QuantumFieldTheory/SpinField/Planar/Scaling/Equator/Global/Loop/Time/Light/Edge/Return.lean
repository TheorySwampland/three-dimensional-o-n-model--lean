module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding

/-! # Returning a strong row approximation to the whole plane -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Light.Plane

attribute [local irreducible] Plane.restrict

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (i : ℕ) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (F : ∀ q : ℕ × ℕ, Wave.Layer (i, q) →L[ℂ] Wave.Layer (i, q))
    (x y : Whole ν)
    (h : Tendsto (fun q : ℕ × ℕ =>
      ‖F q (restrict ν (i, q) x) - restrict ν (i, q) y‖) W (𝓝 0))

include hν hW h in
set_option maxHeartbeats 800000 in
theorem return_of_strong :
    Tendsto (fun q : ℕ × ℕ => (restrict ν (i, q)).adjoint
      (F q (restrict ν (i, q) x))) W (𝓝 y) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hreturn : Tendsto (fun q : ℕ × ℕ =>
      ‖(restrict ν (i, q)).adjoint (restrict ν (i, q) y) - y‖) W (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp (Plane.return_limit hν (pure i) y)).comp
      (eventually_row hW i)
  have hsum := h.add hreturn
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hsum
  let R := restrict ν (i, q)
  change ‖R.adjoint (F q (R x)) - y‖ ≤
    ‖F q (R x) - R y‖ + ‖R.adjoint (R y) - y‖
  refine (norm_sub_le_norm_sub_add_norm_sub _ (R.adjoint (R y)) _).trans (add_le_add ?_ le_rfl)
  rw [← map_sub]
  exact (R.adjoint.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Plane.back_bound ν (i, q)))

include hW h in
set_option maxHeartbeats 800000 in
theorem back_of_strong :
    Tendsto (fun q : ℕ × ℕ => back hν (i, q) (F q (restrict ν (i, q) x)))
      W (𝓝 (step hν y)) :=
  ((step hν).continuous.tendsto y).comp (return_of_strong hν i hW F x y h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
