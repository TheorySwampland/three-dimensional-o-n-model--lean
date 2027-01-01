module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Branch

/-! Find the unique attached subfamily by following the realized parent contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}

open Translation.Packet (packets mem_packets)
open Translation.Vacuum (edges hits)
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free free_disjoint free_contains exists_component)


variable {v w : Branch}

theorem free_subset {I : Type} [d : DecidableEq I] {E : I → Finset I} {R S W V T : Finset I}
    (hw : W ⊆ free E R S V) (ht : Attached E R T) (he : T ⊆ V ∪ W) : T ⊆ V := by
  have hd : d = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rw [hd] at he
  exact free_contains hw ht he

theorem component {I : Type} [d : DecidableEq I] (E : I → Finset I) (R : Finset I)
    {T S : Finset I} (h : T ⊆ S) : ∃ V ⊆ T, Attached E R V ∧ T \ V ⊆ free E R S V := by
  have hd : d = Classical.typeDecidableEq I := Subsingleton.elim _ _
  rw [hd]
  exact exists_component E R h

theorem Branch.Valid.maximal (h : Branch.Valid m H S D M v) (g : Geometry m H r u δ)
    (hp : Agrees p (fuse v)) (he : p ∈ attached m H S M) : p.1 ⊆ v.1.1 := by
  have hw := (rest_iff h.subset (fuse_first v) (fuse_second (h.disjoint g))).mpr h.outside
  have hr := hp.reached_iff.mp (mem_attached.mp he).2
  exact free_subset hw hr hp.1

theorem Branch.Valid.unique (h : Branch.Valid m H S D M v) (h' : Branch.Valid m H S D M w)
    (g : Geometry m H r u δ) (he : fuse v = fuse w) : v = w := by
  have hv := fuse_first v
  have hw := fuse_first w
  rw [he] at hv
  have hx := hw
  rw [← he] at hx
  have hn := Subset.antisymm (h'.maximal g hv h.near) (h.maximal g hx h'.near)
  have hc := hv.eq_of_fst hw hn
  have hu : v.1.1 ∪ v.2.1 = w.1.1 ∪ w.2.1 := congrArg Sigma.fst he
  have hf : v.2.1 = w.2.1 := by
    rw [← union_sdiff_cancel_left (h.disjoint g),hu,hn,union_sdiff_cancel_left (h'.disjoint g)]
  have ha := fuse_second (h.disjoint g)
  rw [he] at ha
  have hd := ha.eq_of_fst (fuse_second (h'.disjoint g)) hf
  exact Sigma.ext hc (show HEq v.2 w.2 from heq_of_eq hd)

theorem exists_split (hd : D ⊆ S) (ha : a ∈ markedPackets H D) (m : ℕ) (M : Finset Site) :
    ∃ v ∈ splits m H S D M, fuse v = a := by
  obtain ⟨ha₀,ha₁⟩ := mem_markedPackets.mp ha
  have hs := ha₀.trans hd
  obtain ⟨V,hv,hatt,hw⟩ := component (edges (lattice H) (title m a.2) S)
    (hits (lattice H) (title m a.2) S M) hs
  let p := part a V
  let q := part a (a.1 \ V)
  let v : Branch := ⟨p,q⟩
  have hp : Agrees p a := part_agrees hv
  have hq : Agrees q a := part_agrees sdiff_subset
  have hv₁ : p.1 = V := part_fst hv
  have hv₂ : q.1 = a.1 \ V := part_fst sdiff_subset
  have hj : Disjoint p.1 q.1 := by
    rw [hv₁,hv₂]
    exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hk : reached m H S M a p.1 := by rw [hv₁]; exact hatt
  have hy : q.1 ⊆ rest m H S M a p.1 := by rw [hv₁,hv₂]; exact hw
  have ht : p ∈ attached m H S M := mem_attached.mpr ⟨hp.1.trans hs,hp.reached_iff.mpr hk⟩
  refine ⟨v,mem_splits.mpr ⟨ht,hp.1.trans ha₀,ha₁.mono hp.1,hq.1.trans hs,
    ha₁.mono hq.1,(rest_iff hs hp hq).mp hy⟩,?_⟩
  have he : (fuse v).1 = a.1 := by
    change p.1 ∪ q.1 = _
    rw [hv₁,hv₂,union_sdiff_of_subset hv]
  apply Agrees.eq_of_fst (a := a) _ (.refl a) he
  refine ⟨le_of_eq he,fun X hX => ?_⟩
  rcases mem_union.mp hX with hX|hX
  · exact ((fuse_first v).2 _ hX).symm.trans (hp.2 _ hX)
  exact ((fuse_second (v := v) hj).2 _ hX).symm.trans (hq.2 _ hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
