module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Cluster

/-! Every lower stop belongs to exactly one priced root. This follows
from the complete lower extension even if the old layout is sparse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (Descends daughter below below_closed below_self mem_below
  earlier root shadows indexDecidable stopDecidable)
open Frontier.Letter.Physical.Window (touching touch_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile)
open Recovery.Layer.Band.Tree (child offset)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m n i k ℓ N l : ℕ} {L : Experiment.Layout m} {Z : Finset Site}
    {A S : Finset L.Index} {x : L.Index} {z : Site}

theorem parent_step (L : Experiment.Layout m) (hi : i < n)
    (hz : (i,z) ∈ (L.grow n).nodes) :
    (i+1,index 0 m z) ∈ (L.grow n).nodes := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      have hl := ((L.grow n).zero_iff).mp hz
      obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hl
      rw [mem_tile.mp hz]
      exact (L.grow n).succ_iff.mpr (((L.grow n).base _).mpr hy)
    | succ i =>
      exact (L.grow n).succ_iff.mpr (ih (by omega) ((L.grow n).succ_iff.mp hz))

theorem priced_ancestor (L : Experiment.Layout m) {t : ℕ} (hi : i+t = k+1)
    (hz : (i,z) ∈ (L.grow (k+1)).nodes)
    (h : ∀ y ∈ L.leaf, (k+1,y) ∈ (L.grow (k+1)).nodes) :
    ∃ y, Sum.inr ⟨(i,z),hz⟩ ∈ (shadows h).sites y := by
  induction t generalizing i z with
  | zero =>
    change i = k+1 at hi
    subst i
    exact ⟨⟨z,(L.priced k z).mp hz⟩,below_self ..⟩
  | succ t ih =>
    have hu : i < k+1 := by omega
    have hv := parent_step L hu hz
    obtain ⟨y,hy⟩ := ih (i := i+1) (by omega) hv
    refine ⟨y,?_⟩
    have he := (shadows h).closed y ⟨(i+1,index 0 m z),hv⟩ hy (offset m z)
    have hs : (L.grow (k+1)).down i (index 0 m z) (offset m z) = z := by
      rw [L.below hu]
      exact add_sub_cancel _ _
    have hd : daughter (L.grow (k+1)) ⟨(i+1,index 0 m z),hv⟩ (offset m z) =
        Sum.inr ⟨(i,z),hz⟩ :=
      congrArg Sum.inr (Subtype.ext (Prod.ext rfl hs))
    rw [hd] at he
    exact he

theorem unique_root (hl : L.Separate) (h : ∀ y ∈ Z, (k+1,y) ∈ L.nodes)
    {u v : ↥Z} (hu : x ∈ (shadows h).sites u) (hv : x ∈ (shadows h).sites v) : u = v := by
  have hh : Frontier.Letter.Physical.root h u = Frontier.Letter.Physical.root h v :=
    Descends.unique hl (mem_filter.mp hu).2 (mem_filter.mp hv).2 rfl
  exact Subtype.ext (congrArg Prod.snd (congrArg Subtype.val (Sum.inr.inj hh)))

theorem owns (L : Experiment.Layout m) (hl : L.Separate)
    (h : ∀ y ∈ L.leaf, (k+1,y) ∈ (L.grow (k+1)).nodes)
    {A : Finset (L.grow (k+1)).Index} (ha : A ⊆ earlier (L.grow (k+1)) k)
    (hn : ∀ x ∈ A, ∃ z, x = Sum.inr z) {x} (hx : x ∈ A) :
    ∃! z, z ∈ touching h A ∧ x ∈ (shadows h).sites z := by
  obtain ⟨⟨⟨i,z⟩,hz⟩,rfl⟩ := hn x hx
  have hi : i+1 ≤ k+1 := (mem_filter.mp (ha hx)).2
  obtain ⟨y,hy⟩ := priced_ancestor L (i := i) (t := k+1-i) (by omega) hz h
  exact ⟨y,⟨(touch_iff h A y).mpr ⟨_,hx,hy⟩,hy⟩,fun _ hv =>
    unique_root (L.grow_separate hl _) h hv.2 hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
