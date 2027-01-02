module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Port
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Window

/-! Physical slots of a local packet consist of every actual group and one ordinary letter at each remaining site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask

open Finset Acceleration
open Register (Packet)
open Circuit.Action (Port)
open Board (vacant)
open scoped Classical
variable {H : ℝ} {B X Y V W U : Finset Site} {D E : Finset (Finset Site)}
    {x : Site} {p : Port}

set_option maxHeartbeats 800000

def part (X B : Finset Site) (D : Finset (Finset Site)) :=
  D.image Port.group ∪ (vacant X B D).image Port.letter

@[simp] theorem old : Port.old ∉ part X B D := by simp [part]

@[simp] theorem group : Port.group Y ∈ part X B D ↔ Y ∈ D := by simp [part]

@[simp] theorem letter : Port.letter x ∈ part X B D ↔ x ∈ X ∧ x ∉ B ∧ x ∉ Register.support D := by
  simp [part,vacant]

structure Tracks (X B : Finset Site) (D : Finset (Finset Site)) : Prop where
  old : B ⊆ X
  active : Register.support D ⊆ X
  inhabited : ∀ Y ∈ D, Y.Nonempty

theorem checked (hb : B ⊆ X) (hd : Register.support D ⊆ X)
    (hp : Packet H D) : Tracks X B D :=
  ⟨hb,hd,fun Y hY => (hp.connected Y hY).1⟩

theorem empty (X : Finset Site) : Tracks X ∅ ∅ :=
  ⟨empty_subset _,by simp [Register.support],by simp⟩

theorem union_support : Register.support (D ∪ E) =
    Register.support D ∪ Register.support E := union_biUnion

theorem apart (hd : Tracks X B D) (he : Tracks Y V E) (h : Disjoint X Y) :
    Disjoint (part X B D) (part Y V E) := by
  refine disjoint_left.mpr fun p hx hy => ?_
  cases p with
  | old => exact old hx
  | group W =>
    obtain ⟨x,hx'⟩ := hd.inhabited W (group.mp hx)
    exact disjoint_left.mp h (hd.active (Register.subset_support (group.mp hx) hx'))
      (he.active (Register.subset_support (group.mp hy) hx'))
  | letter x => exact disjoint_left.mp h (letter.mp hx).1 (letter.mp hy).1

theorem combine (hd : Tracks X B D) (he : Tracks Y ∅ E) (h : Disjoint X Y) :
    part X B D ∪ part Y ∅ E = part (X ∪ Y) B (D ∪ E) := by
  ext p
  cases p with
  | old => simp
  | group W => simp
  | letter x =>
    have hx (h₁ : x ∈ X) : x ∉ Register.support E :=
      fun hy => disjoint_left.mp h h₁ (he.active hy)
    have hy (h₂ : x ∈ Y) : x ∉ Register.support D :=
      fun hx => disjoint_left.mp h (hd.active hx) h₂
    have hv (h₂ : x ∈ Y) : x ∉ B :=
      fun hx => disjoint_left.mp h (hd.old hx) h₂
    simp only [mem_union,letter,notMem_empty,union_support]
    tauto

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Mask
end
