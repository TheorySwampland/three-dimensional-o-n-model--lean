module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Slot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Reserve half the size exponent for the measured observations. The other half pays the phase of the insertion sphere, uniformly over the continuous domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Network MeasureTheory
open Network.Flow (Wide Frame Hulled Sphere Tuning)
open Fold.Time (Margin extent measurable_extent)
open Real (exp log)
open scoped Topology _root_.Ring Classical

variable {κ ι : Type} {F : Frame κ} {δ θ : ℝ}
    {r : ℕ} {o : F.Tables} {α u : Wide}


theorem half (h : Margin F δ) : Margin F (δ/2) :=
  ⟨half_pos h.pos,(mul_le_mul_of_nonneg_right (half_le_self h.pos.le)
    (Real.log_nonneg F.ratio_ge)).trans h.shell⟩

def pay (F : Frame κ) (δ : ℝ) (p : Hulled) :=
  exp (-(δ/2 * extent F p)) * compensate F (δ/2) p

theorem measurable_pay (F : Frame κ) (δ : ℝ) : Measurable (pay F δ) :=
  ((measurable_const.mul (measurable_extent F)).neg.exp).mul (measurable_compensate _ _)

theorem pay_eq (F : Frame κ) (δ : ℝ) (p : Hulled) :
    pay F δ p = exp (-(δ * extent F p)) *
      ((Time.discount F (δ/2)) ^ (F.octave p.2.2.val).natAbs)⁻¹ := by
  rw [pay,compensate,← mul_assoc,← Real.exp_add]
  ring_nf

theorem pay_bound (h : Margin F δ) {ε : ℝ} (hε : ε ≤ δ/2) (p : Hulled) :
    |pay F δ p| ≤ exp (-(ε * extent F p)) * exp (δ/2 * log F.period) := by
  rw [pay,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hε (Time.height_nonneg F _))))
      (compensate_le (half h) p) (abs_nonneg _) (Real.exp_pos _).le

theorem pay_div (h : Margin F δ) {ε : ℝ} (hε : ε ≤ δ/2) (p : Hulled) :
    |pay F δ p / exp (-(ε * extent F p))| ≤ exp (δ/2 * log F.period) := by
  rw [abs_div,abs_of_pos (Real.exp_pos _),div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact pay_bound h hε p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
