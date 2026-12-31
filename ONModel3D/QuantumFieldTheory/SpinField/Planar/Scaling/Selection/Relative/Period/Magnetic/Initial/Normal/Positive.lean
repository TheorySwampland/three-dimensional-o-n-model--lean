module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Normal.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Kernel

/-! The inner chain tested after its finite set of outer readings
is a Borel test of the input. The functional on the time series
of these readings can be any continuous linear functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal

open Network Network.Flow Finset BoundedContinuousFunction
open Slot (Mass Local Line Room)
open Slot.Line (atom atom_apply move move_apply)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (z : Table.Map F.Tone)
local notation "W" => Mass F u

theorem advance (n : ℕ) (L : Table.Map (Local F u)) :
    Tested (fun M => N.eval _ (h.advance n M) L) := by
  unfold Slot.Room.advance
  simp only [N.eval_push]
  exact ⟨_,fun _ => rfl⟩

theorem chain (H : Line W →L[ℝ] ℝ)
    (hf : ∀ j : ℤ, Tested (fun M : W => H (move j 1 (atom M)))) :
    Tested (fun M => H (h.positive (atom M))) := by
  let A := (ContinuousLinearMap.compL ℝ W (Line W) ℝ H).comp
    ((ContinuousLinearMap.compL ℝ W (Line W) (Line W)).flip atom)
  refine Tested.series h.summable.hasSum A ?_
  intro n
  let j := (n:ℤ)+1
  obtain ⟨L,hL⟩ := hf j
  obtain ⟨U,hU⟩ := advance h n L
  refine ⟨U,fun M => ?_⟩
  change H (move j (h.advance n) (atom M)) = _
  rw [← hU]
  dsimp only
  rw [← hL]
  dsimp only
  refine congrArg H (BoundedContinuousFunction.ext fun t => ?_)
  rw [move_apply,atom_apply,move_apply,atom_apply]
  split <;> simp

theorem entry (t : ℤ) (L : Table.Map (Local F u)) :
    Tested (fun M => N.eval _ (h.positive (atom M) t) L) := by
  let H := ((N.eval (Local F u)).flip L).comp (evalCLM ℝ t)
  refine chain h H (fun j => ?_)
  change Tested (fun M : W => N.eval _ (move j 1 (atom M) t) L)
  by_cases he : t-j = 0
  · exact ⟨L,fun M => by dsimp only; rw [move_apply,atom_apply,ite_eq_left he]; rfl⟩
  exact ⟨0,fun M => by dsimp only; rw [move_apply,atom_apply,ite_eq_right he,map_zero,map_zero,
    _root_.zero_apply,map_zero]⟩

variable [Fintype κ]

theorem outer (H : (κ → ℝ) →L[ℝ] ℝ) :
    Tested (fun M => H (Slot.outer h.fit.one h.upper η o z M)) := by
  simp only [Slot.outer,_root_.sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply,map_sum,map_smul,smul_eq_mul,one_apply_eq_self]
  refine Tested.sum _ (P := fun i M => Slot.row h.fit.one h.upper η o i z M *
    H (Pi.single i 1)) (fun i => ?_)
  simp_rw [mul_comm _ (H _)]
  refine Tested.mul ?_ _
  change Tested (fun M => Slot.row h.fit.one h.upper η o i z M)
  simp only [Slot.row,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact Tested.sum _ (P := fun j M => F.ends.left i j * Slot.pairing h.fit.one h.upper η
    (F.topWord j Frame.unit.2) o z M) (fun j => Tested.mul
      (show Tested (fun M => Slot.pairing h.fit.one h.upper η
        (F.topWord j Frame.unit.2) o z M) from ⟨_,fun _ => rfl⟩) _)

theorem feed (H : Line (κ → ℝ) →L[ℝ] ℝ) :
    Tested (fun M => H (move 0 (Slot.outer h.fit.one h.upper η o z) (h.positive (atom M)))) := by
  let T := Slot.outer h.fit.one h.upper η o z
  refine chain h (H.comp (move 0 T)) (fun j => ?_)
  let C := (move j (1 : (κ → ℝ) →L[ℝ] κ → ℝ)).comp atom
  obtain ⟨L,hL⟩ := outer h o z (H.comp C)
  refine ⟨L,fun M => ?_⟩
  rw [← hL]
  change H (move 0 T (move j 1 (atom M))) = H (move j 1 (atom (T M)))
  refine congrArg H (BoundedContinuousFunction.ext fun t => ?_)
  rw [move_apply,sub_zero,move_apply,atom_apply,move_apply,atom_apply]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Normal
end
