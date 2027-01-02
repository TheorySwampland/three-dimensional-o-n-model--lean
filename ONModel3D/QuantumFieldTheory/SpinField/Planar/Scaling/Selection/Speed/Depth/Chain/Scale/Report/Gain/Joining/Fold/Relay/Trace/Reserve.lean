module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Price
import Mathlib.Tactic.Positivity

/-! Leave the scale of the initial truncation unchanged when increasing the final accuracy of the representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Filter Real
open MeasureTheory Network
open Network.Flow.Mark (Book)
open TreeJet (Setting)
open Clock (Budget)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {σ ε M B R : ℝ} {i j k l N : ℕ}

theorem reserve (u : Setting ν b D A₀ C₀ q a) (k l : ℕ) (σ M : ℝ) :
    ∃ t : Budget u k l 2 σ, M ≤ t.M := by
  let x := 2+σ-l*log a.r + Clock.overhead l 1 2 (1+u.L)
  let y := max M (max 1 x)
  obtain ⟨c,hc,he⟩ := Clock.error u l k (Clock.base_one u 2) y
  exact ⟨⟨y,c,(le_max_left ..).trans (le_max_right ..),hc,
    (le_max_right ..).trans (le_max_right ..),he⟩,le_max_left ..⟩

theorem settled (t : Budget u k l 2 σ) (hj : 1 ≤ j) (hσ : 0 < σ) (r : ℝ) :
    (t.fee r j hj).Paid 1 0 1 := by
  have hp := t.paid r hj (one_le_exp_iff.mpr (by positivity)) (exp_pos _).le
  refine ⟨zero_le_one,hp.bound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le)
      (Nat.cast_nonneg _))) (pow_nonneg a.pos.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
