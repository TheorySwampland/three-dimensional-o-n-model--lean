module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Color.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry


/-! Signed covariance of a remote test, including tests with a surrounding marked chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color

open Network Network.Flow Finset Module
open Flow.Slot (Mass Room)
open Mark.Orbit (push permute polarity)
open Mark.Book (Remote)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide} {n : ℕ}
    {P : Probes n F q} {R : Family → Jet ℂ n}


variable (g : Signed (Fin 2)) {O : Family}

theorem permuted_remote (ho : Remote F O) : Remote F (permute g O) := by
  obtain ⟨u,hu⟩ := Link.Sheet.bounded (F := F) (w := O) ⟨ho.legal,ho.tuned⟩
  have h := Mark.Orbit.valid g hu
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  have he (x : Item) : Mark.Tree.Clear F.protect F.ratio.val (Mark.Orbit.changeItem g x) ↔
      Mark.Tree.Clear F.protect F.ratio.val x := by cases x <;> rfl
  exact (he _).mpr (ho.clear i)

theorem permuted_exterior (ho : Mark.Exterior O) : Mark.Exterior (permute g O) := by
  have he (x : Item) : (Mark.Orbit.changeItem g x).center = x.center := by cases x <;> rfl
  have hh (x : Item) : (Mark.Orbit.changeItem g x).marks = x.marks := by cases x <;> rfl
  have hm (i : Fin O.1) : ((permute g O).2 i).center = (O.2 i).center := he _
  refine ⟨fun i => (hh _).trans (ho.1 i),fun i j hij => ho.2.1 ?_,fun i => ?_⟩
  · exact (hm i).symm.trans (hij.trans (hm j))
  exact fun hi => ho.2.2 i ((hm i).symm.trans hi)

variable (h : Room F q η γ) (hc : Full.Chart η P R) (hs : Full.Signs F R)
include h hc hs in
theorem rotated (ho : Remote F O) (V : Values n (Mass F q)) :
    pair (P O) (fun j => push g (V j)) =
      polarity g (permute g⁻¹ O) • pair (P (permute g⁻¹ O)) V := by
  have hv := permuted_remote g⁻¹ ho
  have he := Full.turn g hc hs (O := permute g⁻¹ O)
    (fun w => ⟨hv.join h.fit h.upper w.property,Flow.Slot.tuned_join F hv.tuned w.property.2.1⟩) V
  rwa [Full.permute_inverse] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Color
end
