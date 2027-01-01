module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Panel
import Mathlib.Tactic.Linarith

/-! At every transition, the current report is priced by its own
independent box and by the next wall. The next channel is invisible
inside the former. This also fixes the reference for a zero-step arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan

open Critical Reference TreeJet NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open scoped Classical

variable {A : Type} [Fintype A] {m N j B n i L : ℕ} {p : Site}
    {K : Channel (width m) A} {R ρ τ b r : Spacing}
    (h : Plan m N j B n p R ρ τ b r) (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)

attribute [local instance] Panel.finite

include h in
theorem previous_le (L i : ℕ) : wall L B R r (i-1) ≤ wall L B R r i := by
  have hb : 1 ≤ B := Nat.one_le_cast (α := ℝ) |>.mp (by rw [← h.ratio]; linarith only [h.large])
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (Nat.sub_le _ _))

theorem reference (hi : i ≤ n) :
    (h.panel hc P i).charge = (h.panel hc P i).kernel.reference P (center 0 L p)
      (wall L B R r (i-1)) (wall L B R r i) := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi),Nat.add_sub_cancel,wall_next]
    rfl

theorem housed (hi : i ≤ n) :
    (h.panel hc P i).kernel.Housed P (center 0 L p) (wall L B R r (i-1)) := by
  cases i with
  | zero => exact (h.zone 0 hi).placed.first_housed (h.zone 0 hi).inserted P (h.fit L 0)
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi),Nat.add_sub_cancel]
    exact (h.zone i (Nat.le_of_succ_le hi)).placed.housed hc P (h.fit L i)

theorem dominates {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℝ}
    (hf : Forward ν M) (hi : i ≤ n) :
    (h.panel hc P i).charge.Domination M := by
  rw [h.reference hc P hi]
  exact Kernel.dominates _ P _ (h.wall_pos L ((Nat.sub_le i 1).trans hi))
    (h.previous_le L i) hf (h.housed hc P hi)

set_option maxHeartbeats 900000 in
theorem remote (hi : i ≤ n) (hp : 0 < i) :
    ∀ o, DependsOn ((h.panel hc P (i+1)).kernel.recentered P (center 0 L p) o)
      (box (wall L B R r (i-1)-1) : Set Site)ᶜ := by
  rw [h.panel_next hc P hi]
  cases i with
  | zero => exact (lt_irrefl _ hp).elim
  | succ i =>
    rw [Nat.add_sub_cancel]
    exact (h.zone (i+1) hi).placed.remote hc P (separated h.ratio h.large L R r i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan
end
