module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Canvas
import Mathlib.Tactic.Positivity

/-! Pass every multi-cell bound and its support through compression.
The magnetic normalization is kept explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open scoped Classical
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {E W G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Canvas X) (d : Canvas Y)

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

variable {c d} (a : Projection.Section E W) {A : Body c E →L[ℝ] Body d E}
    {i : Finset X} {u : W} (z : ℝ)

theorem amount (t : Finset Y) (ht : t ∈ d.live) :
    Canvas.amount (reduce c d a A z) i u t =
      |z| * ‖a.pull (d.atSet ℝ (fun _ => E) t (A (c.inject ℝ (fun _ => E) i (a.push u))))‖ := by
  change ‖d.atSet ℝ (fun _ => W) t
    (z • each d a.pull (A (each c a.push (c.inject ℝ (fun _ => W) i u))))‖ = _
  rw [each_on,map_smul,each_at _ _ _ ht,norm_smul,Real.norm_eq_abs]

theorem column (hp : ∀ x, ‖a.push x‖ = ‖x‖) (hq : ∀ x, ‖a.pull x‖ ≤ ‖x‖)
    {N : Y → Finset X} {C D : ℝ} (hc : |z| * C ≤ D)
    (h : Canvas.Column A N C i (a.push u)) :
    Canvas.Column (reduce c d a A z) N D i u := by
  constructor
  · calc
      _ ≤ ∑ t ∈ d.live, |z| * Canvas.amount A i (a.push u) t := by
        refine sum_le_sum fun t ht => ?_
        rw [amount a z _ ht]
        exact mul_le_mul_of_nonneg_left (hq _) (abs_nonneg _)
      _ ≤ |z| * (C * ‖a.push u‖) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
      _ ≤ _ := by rw [hp,← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  intro t ht hz
  refine h.2 t ht fun he => hz ?_
  rw [amount a z t ht]
  unfold Canvas.amount at he
  rw [norm_eq_zero.mp he,map_zero,norm_zero,mul_zero]

theorem point {j : Finset Y} (D : E →L[ℝ] E)
    (h : ∀ x, A (c.inject ℝ (fun _ => E) i x) = d.inject ℝ (fun _ => E) j (D x)) (y : W) :
    reduce c d a A z (c.inject ℝ (fun _ => W) i y) =
      d.inject ℝ (fun _ => W) j ((z • a.part D) y) := by
  change z • each d a.pull (A (each c a.push (c.inject ℝ (fun _ => W) i y))) = _
  rw [each_on,h,each_on,← map_smul]
  rfl

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
