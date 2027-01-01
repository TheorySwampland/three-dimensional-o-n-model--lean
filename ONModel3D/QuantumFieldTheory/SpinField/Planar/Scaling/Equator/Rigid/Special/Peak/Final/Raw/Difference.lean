module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Pricing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Pair two sensor widths against the same response. The comparison
cost is paid only after integrating each vector probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile.Regular

variable {P : Tile} {L : ℝ} {q : Point 2}
variable (e : Regular P B L q)
include e

open scoped BoundedContinuousFunction
variable {Q : Tile} (f : Regular Q B L q)
include f

theorem difference : Axis.Operator.Kernel (fun x => e.vector x-f.vector x) :=
  ⟨e.vector_continuous.sub f.vector_continuous,fun _ hx => by
    rw [e.vector_zero hx.le,f.vector_zero hx.le,sub_zero]⟩

theorem average_sub (hf : P.factor = Q.factor) (z w : Point 2) :
    (∫ x, Axis.ramp x z • (e.vector x-f.vector x)) w =
      P.factor⁻¹ * (P.test z w-Q.test z w) := by
  simp only [smul_sub]
  rw [integral_sub (Axis.Operator.kernel_integrable e.operator_kernel z)
    (Axis.Operator.kernel_integrable f.operator_kernel z)]
  change (∫ x, Axis.ramp x z • e.vector x) w - (∫ x, Axis.ramp x z • f.vector x) w = _
  rw [e.average,f.average,hf,mul_sub]

theorem price_sub {R : Fin 7 → Point 2 → (Point 2 →ᵇ ℝ) →L[ℝ] ℝ}
    (hf : P.factor = Q.factor) (hC : 0 < C) (h : ∀ z : Point 2, ‖z‖ ≤ 1 →
      Moment.Test B q (fun w => (P.test z w-Q.test z w)/C)) (hr : Axis.Operator.Response R)
    (hp : ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
      Moment.Test B q g → |R 6 z g| ≤ A) :
    |∫ x, R 0 x (e.vector x-f.vector x)| ≤ 8*A*C/P.factor := by
  refine (price_of_test hr (e.difference f) (div_pos e.factor_pos hC) ?_ hp).trans_eq ?_
  · intro z hz
    convert h z hz using 1
    funext w
    change (P.factor/C) * (∫ x, Axis.ramp x z • (e.vector x-f.vector x)) w = _
    rw [e.average_sub f hf]
    have ht := e.factor_pos
    field_simp
  rw [div_div_eq_mul_div]
  ring

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
