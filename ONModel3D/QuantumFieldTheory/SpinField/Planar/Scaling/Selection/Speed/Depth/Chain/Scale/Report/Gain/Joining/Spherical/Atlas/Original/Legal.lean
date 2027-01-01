module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Move
import Mathlib.Tactic.Linarith

/-! Every local plain input remains admissible, and two transported
inputs from distinct cells are automatically free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Metric MeasureTheory Finset
open scoped Classical

namespace Original
open Slot (Local)
variable {κ : Type} {F : Frame κ} {u τ : ℝ}
    {s : Resolution} {m : ℕ} {i : Fin (s.count m)}



theorem located (h : Fit F) (hu : u < 1/2) (w : Local F u) (j : Fin w.val.1) :
    (w.val.2 j).center ∈ domain ∧ (w.val.2 j).first ≤ 1 := by
  have hl := ((w.val.2 j).last_pos F.ratio_ge)
  have ha := mul_pos h.pos hl
  have hw := (w.property.2.2 j).trans hu
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · linarith
  have hf := (w.val.2 j).first_le F.ratio_ge
  have he := le_mul_of_one_le_left hl.le h.one
  linarith only [hf,he,hw,norm_nonneg (w.val.2 j).center]

theorem protected_width (h : Fit F) {w : Local F u} (hw : Plain w.val)
    {j k : Fin w.val.1} (hj : j ≠ k) :
    F.protect * (w.val.2 j).first + F.protect * (w.val.2 k).first <
      QFTInfra.Foundation.radius ((w.val.2 j).center - (w.val.2 k).center) := by
  have hu (l : Fin w.val.1) : (w.val.2 l).hole F.protect = 0 ∧
      (w.val.2 l).last F.ratio.val = (w.val.2 l).first := by
    have he := hw l
    cases hq : w.val.2 l with
    | inl x => exact ⟨rfl,rfl⟩
    | inr x => rw [hq] at he; exact (Nat.succ_ne_zero _ he).elim
  have hpos (l : Fin w.val.1) := mul_pos h.pos ((w.val.2 l).last_pos F.ratio_ge)
  rcases w.property.1 hj with ha|ha|ha
  · rwa [Apart,(hu j).2,(hu k).2] at ha
  · rw [Within,(hu k).1] at ha
    exact (ha.not_ge (add_nonneg (Mobius.radius_nonneg _) (hpos j).le)).elim
  rw [Within,(hu j).1] at ha
  exact (ha.not_ge (add_nonneg (Mobius.radius_nonneg _) (hpos k).le)).elim

namespace Guard

variable (g : Guard s m i τ F.protect)

theorem legal (h : Fit F) (hu : u < 1/2) (w : Local F u) (hw : Plain w.val) :
    Legal F.protect F.ratio.val (g.transfer w.val).2 := by
  intro j k hj
  obtain ⟨hx,hr⟩ := located h hu w j
  obtain ⟨hy,ht⟩ := located h hu w k
  exact Or.inl (g.separate hx hy (w.val.2 j).first_pos hr (w.val.2 k).first_pos ht
    (protected_width h hw hj))

theorem free {j : Fin (s.count m)} (g' : Guard s m j τ F.protect)
    (h : Fit F) (hu : u < 1/2) (w v : Local F u) (hij : i ≠ j) :
    FreePair F.protect F.ratio.val (g.transfer w.val) (g'.transfer v.val) := by
  intro a b
  obtain ⟨hx,hr⟩ := located h hu w a
  obtain ⟨hy,ht⟩ := located h hu v b
  have ha := (g.small (w.val.2 a).first_pos hr hx).trans (min_le_left _ _)
  have hb := (g'.small (v.val.2 b).first_pos ht hy).trans (min_le_left _ _)
  exact Or.inl (((add_le_add ha hb).trans_eq (add_halves _)).trans_lt (apart s m i hij hx hy))

end Guard
end Original

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
