module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
import Mathlib.Tactic.Linarith

/-! The actual old shell thickness is retained after changing
origins. The lower bounds on every radius transfer literally,
while separation and containment use the perturbed centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Allowed Ready)
open TreeJet.Layout (point diameter smallBox Placed)
open Survey (Index thickness extentBox)
open Contact (marks Words)
open Target (atom atom_mem)
open scoped Classical

set_option maxHeartbeats 750000

variable {κ A : Type} [Fintype A] {F : Flow.Frame κ} {b : Book κ} {m g j : ℕ} {t : F.Tone}
    {K : Channel (width m) A} {w : Words t} {ε : ℝ} {v : List Signal.Mark}


theorem record (h : List.Forall₂ Nearby (marks b t j w) v) (hw : Ready ε t j w)
    (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hb : b.unit.val ≤ 1) (hε : 16 ≤ (g:ℝ)*ε) (hp : Expense.Record K g j (marks b t j w)) :
    Expense.Record K g j v := by
  have hmax (i : Index v) : (v.get i).2.1 ≤ width m * width m^j := by
    rw [(entry h i).size]
    exact hp.upper _
  have hc := hp.parcel.gaps
  have hs (i : Index v) : width m * (g * thickness 4 j) ≤ (v.get i).2.1 := by
    rw [(entry h i).size]
    exact (hc.2.2.2 _).1
  have hd (i : Index v) : g ≤ (v.get i).2.1 :=
    (Nat.le_mul_of_pos_right _ hc.2.1).trans
      ((Nat.le_mul_of_pos_left _ (width_pos m)).trans (hs i))
  refine ⟨hp.large,hp.interior,hp.base,hp.positive,?_,
    placed h hw hm hA hp.large hp.upper hp.position,hmax⟩
  refine ⟨h.length_eq.symm.trans_le hp.parcel.count,⟨hc.1,hc.2.1,?_,?_⟩,?_⟩
  · intro i k hne
    exact spaced (at_point h hw i) (at_point h hw k)
      (hw.safe.allowed _ (atom_mem _)) (hw.safe.allowed _ (atom_mem _))
      (apart h hw hne) hb hp.positive hε (hd i) (hd k)
  · intro i
    rw [(entry h i).size]
    exact hc.2.2.2 _
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have hu := Survey.support_width hp.interior hp.base hp.positive hc.2.1 (hs i) hi
  have he := space h hw hm hA hp.large hp.upper i
  have hi' := (Nat.cast_le (α := ℝ)).mpr (hmax i)
  apply mem_box_norm.mpr
  unfold smallBox at he
  unfold extentBox
  push_cast at he hi' ⊢
  linarith only [hu,he,hi',Nat.cast_nonneg (α := ℝ) (width m),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (width m)) (pow_nonneg (Nat.cast_nonneg (width m)) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
