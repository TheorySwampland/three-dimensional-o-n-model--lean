module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Distance

/-! The same shifted list can be read by the original margin
argument at the original depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align

open Critical Network TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (marks Words)
open Reconcile.Shift (Margin)
open Survey (Index)
open scoped Classical

set_option maxHeartbeats 750000

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {m j n₀ : ℕ} {t : F.Tone}
    {w : Words t} {ε : ℝ} {v : List Signal.Mark} {ρ : Spacing}


theorem margin (h : List.Forall₂ Nearby (marks b t j w) v) (hw : Ready ε t j w)
    (hm : F.period = (width m:ℝ)) (hA : 1 ≤ F.protect)
    (hb : b.unit.val ≤ 1) (hρ : 2*ρ.val ≤ ε)
    (hp : Margin m j n₀ ρ (fun i : Index (marks b t j w) => (marks b t j w).get i)) :
    Margin m j n₀ ρ (fun i : Index v => v.get i) := by
  have hj : 25*width m ≤ j := (Nat.le_succ _).trans hp.large
  have he := placed h hw hm hA hj hp.upper hp.big
  refine ⟨hp.large,hp.start,hp.narrow,placed h hw hm hA hj hp.upper hp.small,he,?_,
    space h hw hm hA hj hp.upper,?_⟩
  · intro i
    rw [(entry h i).size]
    exact hp.upper _
  intro i l hil
  exact fields (at_point h hw i) (at_point h hw l)
    (hw.safe.allowed _ (Target.atom_mem _)) (hw.safe.allowed _ (Target.atom_mem _))
    (apart h hw hil) hb hρ (he i) (he l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align
end
