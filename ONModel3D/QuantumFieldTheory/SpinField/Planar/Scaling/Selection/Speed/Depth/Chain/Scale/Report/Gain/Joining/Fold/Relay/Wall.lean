module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Mark.Packet

/-! Realize each exact correction as an ordinary wall erasure on the common table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω κ : Type} [Fintype Ω]

open Cut
namespace System

variable (S : System Ω κ) (i : ℕ)

def slots : Slot (Ω → Direction) (κ × κ) → Direction :=
  Sum.elim (fun w => S.law.law w.prod) (fun ab => S.inverse i ab.1 ab.2)

def wall : Wall (Ω → Direction) (κ × κ) κ where
  inside a := Program.word {S.inside i a}
  outside a := Program.word {S.outside i a}
  key a b := (a,b)

theorem single (X : Ω → Direction) :
    display id (S.slots i) (Program.word {X}) = X := by
  rw [display_word]
  simp

theorem evaluate (P : Program (Ω → Direction) (κ × κ)) :
    P.finish C (S.slots i) = S.law.law (display id (S.slots i) P) := by
  rw [law_display]
  simp only [Program.finish,Multiset.map_id]
  rfl

theorem row_exact (X : Ω → Direction) (a : κ) :
    Mark.sealedRow (S.slots i) (S.wall i) (Program.word {X}) a =
      S.law.law (S.outside i a * X) := by
  rw [Mark.sealedRow,S.evaluate,display_mul,wall]
  rw [S.single,S.single]

variable [Fintype κ]

theorem contraction_eq (X : Ω → Direction) (a : κ) :
    contraction (S.slots i) (S.wall i) (Program.word {X}) a = S.gain i a X := by
  rw [S.gain_apply,contraction]
  exact sum_congr rfl fun b _ => congrArg (S.inverse i a b * ·) (S.row_exact i X b)

theorem erase (X : Ω → Direction) :
    display id (S.slots i) ((S.wall i).erase (Program.word {X})) = S.step i X := by
  rw [display_erase,S.single,S.step_apply]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [S.contraction_eq]
  change _ * display id (S.slots i) (Program.word {S.inside i a}) = _
  rw [S.single]
  rfl

end System

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
