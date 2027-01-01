module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Transfer a uniform estimate on normalized local tests to the
diagonal probe pairing at a fixed spatial tile. -/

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

variable {R : Fin 7 → Point 2 → (Point 2 →ᵇ ℝ) →L[ℝ] ℝ}

omit e in
theorem price_of_test {K : Point 2 → Point 2 →ᵇ ℝ} {d : ℝ}
    (hr : Axis.Operator.Response R) (hk : Axis.Operator.Kernel K)
    (hd : 0 < d) (h : ∀ z : Point 2, ‖z‖ ≤ 1 →
      Moment.Test B q (d • (∫ x, Axis.ramp x z • K x) : Point 2 →ᵇ ℝ))
    (hp : ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
      Moment.Test B q g → |R 6 z g| ≤ A) :
    |∫ x, R 0 x (K x)| ≤ 8 * (A / d) := by
  refine Axis.Operator.diagonal hr hk fun z hz => ?_
  have hh := hp z hz _ (h z hz)
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos hd,mul_comm] at hh
  exact (le_div_iff₀ hd).mpr hh

theorem price (hC : 1 ≤ C) (h : TestBound L C) (hr : Axis.Operator.Response R)
    (hp : ∀ z : Point 2, ‖z‖ ≤ 1 → ∀ g : Point 2 →ᵇ ℝ,
      Moment.Test B q g → |R 6 z g| ≤ A) :
    |∫ x, R 0 x (e.vector x)| ≤ 8*A*P.toll B C/P.factor := by
  refine (price_of_test hr e.operator_kernel (div_pos e.factor_pos (e.toll_pos hC))
    (fun _ hz => e.average_test hC h hz) hp).trans_eq ?_
  rw [div_div_eq_mul_div]
  ring

end Tile.Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
