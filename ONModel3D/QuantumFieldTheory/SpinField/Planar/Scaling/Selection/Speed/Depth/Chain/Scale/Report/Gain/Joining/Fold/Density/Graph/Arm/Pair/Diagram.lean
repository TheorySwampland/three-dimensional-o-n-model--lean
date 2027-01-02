module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Standard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The two reference legs retain their common color. When the
insertion lies very near an end, choose a smaller reference unit
at the relative clock of the inserted ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open WordJet (Direction)
open Relay.Era.Middle.Reference (pair)
open Lag.Puncture (Tile.axis)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}

def unit (F : Frame κ) (N : Tuning κ) (u v : ℤ) :=
  F.finer N.apart * F.finer (u-v).toNat

def line (a : Spacing) (i : Fin 2) : Flow.Family :=
  ⟨2,fun k => Sum.inl (if k = 0 then 0 else Pi.single 0 1,a,i)⟩

def diagram (F : Frame κ) (N : Tuning κ) (u v : ℤ) (i : Fin 2) :=
  line (unit F N u v) i

theorem plain (a : Spacing) (i : Fin 2) : Plain (line a i) := fun _ => rfl

theorem word (F : Frame κ) (a : Spacing) (i : Fin 2) :
    Flow.Mark.word Direction (line a i) = pair 0 (F.tone 0) a i := by
  rw [Flow.Mark.word,pair]
  change (∏ k : Fin 2, Flow.Mark.token Direction ((line a i).2 k).pin) = _
  rw [Fin.prod_univ_two,zero_add]
  have h : (F.tone 0).val = 1 := zpow_zero _
  rw [h]
  rfl

theorem legal (i : Fin 2) {a : Spacing} (h : F.protect * a.val < 1/4) :
    Legal F.protect F.ratio.val (line a i).2 := by
  have hx : radius (0 - (Pi.single 0 1 : Point 2)) = 1 := by
    rw [radius_flip]
    simp [radius,Pi.single_apply]
  have hf : Free F.protect F.ratio.val (.inl (0,a,i)) (.inl (Pi.single 0 1,a,i)) :=
    Or.inl ((show F.protect*a.val + F.protect*a.val < 1 by linarith).trans_eq hx.symm)
  change Pairwise (fun j k : Fin 2 => Free F.protect F.ratio.val ((line a i).2 j) ((line a i).2 k))
  intro j k hj
  fin_cases j <;> fin_cases k
  · exact absurd rfl hj
  · exact hf
  · exact hf.symm
  · exact absurd rfl hj

theorem tuned (F : Frame κ) (N : Tuning κ) (u v : ℤ) (i : Fin 2) :
    F.Tuned (diagram F N u v i) := by
  obtain ⟨n,hn⟩ := Room.power_mul (Room.finer_power F N.apart)
    (Room.finer_power F (u-v).toNat)
  exact fun _ => Flow.Slot.tuned_of_power F hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
