module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Menu
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Combine the window tests in one nonnegative loss. A finite menu works simultaneously over a bounded range of marker signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Normalize (Slot)
open Response.Block (Ready signal)
open scoped Classical Topology

namespace Signal

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {n m : ℕ} {t D V τ z b b₀ b₁ H : ℝ} {μ : FieldLaw 2}
    {ψ : RealTest} {f : I → RealTest} {g : J → RealTest} {U : Reader (A × Tag.Bits)}


def fee (D t V : ℝ) (y : Slot I J → ℝ) :=
  Normalize.power y / D + (Normalize.energy y - 1)^2 / (t^2)^2 + ‖y‖^4 / V

def penalty (D t V τ : ℝ) (x y : Slot I J → ℝ) :=
  fee D t V y + 4 * ‖x-y‖^2 / τ

theorem fee_nonneg (hD : 0 < D) (t : ℝ) (hV : 0 < V) (y : Slot I J → ℝ) :
    0 ≤ fee D t V y := by
  have h := Normalize.power_nonneg y
  unfold fee
  positivity

theorem nonnegative (hD : 0 < D) (t : ℝ) (hV : 0 < V) (hτ : 0 < τ)
    (x y : Slot I J → ℝ) : 0 ≤ penalty D t V τ x y :=
  add_nonneg (fee_nonneg hD t hV y) (by positivity)

theorem perturb (hD : 0 < D) (t : ℝ) (hV : 0 < V) (hτ : 0 < τ)
    (x z : Slot I J → ℝ) (hx : dist x z ≤ Real.sqrt τ/16) (y : Slot I J → ℝ) :
    penalty D t V τ x y ≤ 2*penalty D t V τ z y + 1/32 := by
  have hh : ‖x-y‖ ≤ Real.sqrt τ/16 + ‖z-y‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact (dist_triangle _ z _).trans (add_le_add hx le_rfl)
  have he : 4 * ‖x-y‖^2 / τ ≤ 2*(4 * ‖z-y‖^2 / τ) + 1/32 := by
    field_simp
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
      sq_nonneg (Real.sqrt τ/16-‖z-y‖),Real.sq_sqrt hτ.le]
  unfold penalty
  linarith only [he,fee_nonneg hD t hV y]

theorem select (I J : Type) [Fintype I] [Fintype J] (hD : 0 < D) (t : ℝ)
    (hV : 0 < V) (hτ : 0 < τ) (H : ℝ) :
    ∃ M : (Slot I J → ℝ) → Slot I J → ℝ, Measurable M ∧
      Continuous (fun x => penalty D t V τ x (M x)) ∧
      ∀ x, ‖x‖ ≤ H → ∀ y, penalty D t V τ x (M x) ≤ 4*penalty D t V τ x y + 5/32 :=
  menu (fun y => continuous_const.add
    ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).div_const _))
    (nonnegative hD t hV hτ) (by positivity) (perturb hD t hV hτ) H

end Signal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
