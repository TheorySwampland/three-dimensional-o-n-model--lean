module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Operation

/-! If two readers agree on every ready original word, each printed slot of a valid program agrees, including both halves of every wall matrix. The whole open state is therefore unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark
open WordJet (Direction)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Ready)
open Limb (lettersAt)
open Contact (Words)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : Book κ} {t : F.Tone} {j P : ℕ}
    {z : Point 2} {ε R : ℝ} {u : Words t} {w : Multiset Leg}
    {O : Multiset Leg → Prop}
    {L L' : Space Direction →ₗ[Direction] Direction}

open Reconcile.Dynamic (physical dual state gate)
open Magnetic.Word.Geometry (Suitable)
open PowerSeries (C)
open Finset

variable [Fintype κ] [DecidableEq κ]

theorem slot (he : ∀ u, Ready ε t j u → physical b L' t u = physical b L t u)
    (v : Contact.Slot t) (hv : Suitable ε b.base b.inner b.outer t j v) :
    Contact.fill b t (physical b L' t) v = Contact.fill b t (physical b L t) v := by
  rcases v with u | ⟨i,d,x,y⟩
  · exact he u hv
  have h : (Contact.wall b t i d).matrix C (physical b L' t) =
      (Contact.wall b t i d).matrix C (physical b L t) := by
    ext l r : 1
    rw [Cut.Wall.matrix,Cut.Wall.matrix,Matrix.of_apply,Matrix.of_apply,Cut.Program.mean,
      Cut.Program.mean]
    exact sum_congr rfl fun n _ => congrArg (_ * ·) (he _ (hv.2 l r n))
  rw [Contact.fill,Contact.fill,h]

theorem expansion (b : Book κ) (L : Space Direction →ₗ[Direction] Direction) (t : F.Tone) :
    state b L (dual b L) F t.val.val =
      ∑ i, (algebraMap ℝ Direction ((Contact.code b t).weight i) *
        (((Contact.code b t).done i).map (Contact.fill b t (physical b L t))).prod) •
        Limb.original b t ((Contact.code b t).free i) := by
  rw [state,Source.expansion,Reconcile.Dynamic.slots]
  rfl

theorem program (h : Contact.Valid b t ε j)
    (he : ∀ u, Ready ε t j u → physical b L' t u = physical b L t u) :
    state b L' (dual b L') F t.val.val = state b L (dual b L) F t.val.val := by
  rw [expansion,expansion]
  refine sum_congr rfl fun i _ => ?_
  have hx : ((Contact.code b t).done i).map (Contact.fill b t (physical b L' t)) =
      ((Contact.code b t).done i).map (Contact.fill b t (physical b L t)) :=
    Multiset.map_congr rfl fun v hv => slot he v (h i v (Multiset.mem_cons.mpr (Or.inr hv)))
  rw [hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
