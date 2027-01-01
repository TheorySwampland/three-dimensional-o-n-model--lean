module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The chord metric on the bounded central chart loses at most a factor two. The same factor suffices for the hole of an enclosing chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

theorem unit_lower {x : Point 2} (h : QFTInfra.Foundation.radius x ≤ 2) : 1/2 ≤ Atlas.unit x := by
  have he := Atlas.unit_lower (K := 1) x (by simpa using h)
  norm_num at he
  exact he

theorem double_length (z : Atlas.Space) {x y : Point 2}
    (hx : QFTInfra.Foundation.radius x ≤ 2) (hy : QFTInfra.Foundation.radius y ≤ 2) :
    QFTInfra.Foundation.radius (x-y) ≤ 2 * dist (Atlas.chart z x) (Atlas.chart z y) := by
  have hu : 1/2 ≤ Real.sqrt (Atlas.unit x * Atlas.unit y) := by
    rw [Real.le_sqrt (by norm_num) (mul_pos (Atlas.unit_pos _) (Atlas.unit_pos _)).le]
    rw [sq]
    exact mul_le_mul (unit_lower hx) (unit_lower hy) (by norm_num) (Atlas.unit_pos _).le
  rw [Atlas.chart_dist,← mul_assoc]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [hu])

theorem hole_large (hD : 0 < D) (h : 2*D ≤ A)
    (x : Item) (hx : QFTInfra.Foundation.radius x.center ≤ 2) : x.hole A ≤ Atlas.unit x.center * x.hole D := by
  have hA : 0 < A := by linarith only [hD,h]
  cases x with
  | inl x => exact (mul_zero _).ge
  | inr x =>
    change x.2.1.val/A ≤ _ * (x.2.1.val/D)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (unit_lower hx)
      (div_pos x.2.1.property hD).le)
    have hp := x.2.1.property
    field_simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hp.le

theorem doubled (hD : 0 < D) (h : 2*D ≤ A)
    (hB : 1 ≤ B) (x : Item) :
    2 * (D * (Atlas.unit x.center * x.last B)) ≤ A * x.last B := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (x.last_pos hB).le (Atlas.unit_le _))
    (mul_pos (by norm_num) hD).le).trans (mul_le_mul_of_nonneg_right h (x.last_pos hB).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
