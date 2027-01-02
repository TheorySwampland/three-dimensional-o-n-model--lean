module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Spot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Shell.Geometry

/-! Using one position per gap recovers the same closed protection and an open strip containing the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Finset MeasureTheory
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info info_le)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Real (exp)
open scoped Classical

variable {t : ℝ}

theorem gap_buffered {I : Type} (ht : 100 ≤ t) (x : I → Point 2) (r : I → Spacing)
    (hp : (Set.univ : Set I).PairwiseDisjoint (fun i => (gapRing (x i) (r i)).shell t)) :
    Buffered (fun i => gapSpot ht (x i) (r i)) (fun _ => 1) t := by
  let p := fun i => gapSpot ht (x i) (r i)
  have he (i : Position (fun _ : I => 1)) :
      bandRing p (fun _ => 1) ht i = gapRing (x i.1) (r i.1) := by
    have ext (a b : Nest.Ring) (hp : a.pos = b.pos) (hs : a.size = b.size) : a = b := by
      cases a
      cases b
      simp only [Nest.Ring.mk.injEq]
      exact ⟨hp,hs⟩
    refine ext _ _ rfl ?_
    change 10 * reach p _ t i = 10 * (r i.1).val
    refine congrArg (10 * ·) ?_
    rw [reach,Fin.eq_zero i.2]
    exact gapSpot_size ht _ _
  intro ht' i _ j _ hij
  change Disjoint ((bandRing p _ ht i).shell t) ((bandRing p _ ht j).shell t)
  rw [he,he]
  refine hp (Set.mem_univ i.1) (Set.mem_univ j.1) (fun e => hij ?_)
  exact Sigma.ext e (heq_of_eq (Subsingleton.elim _ _))

theorem gap_annuli {I : Type} (ht : 100 ≤ t) (x : I → Point 2) (r : I → Spacing)
    (i : Position (fun _ : I => 1)) :
    band (x i.1) (r i.1).val ⊆
      annuli (fun j => gapSpot ht (x j) (r j)) t (fun _ => 1) i := by
  rw [annuli,Fin.eq_zero i.2]
  exact gapSpot_strip ht _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
