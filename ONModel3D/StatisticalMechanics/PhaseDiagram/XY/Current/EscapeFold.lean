module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentEscape
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentLayer

/-! A segment from the first marked layer to the other one must use
a crossing bond before returning to the mark. Its first half-edge gives
one of the distinct exit witnesses in the first layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment

open Label Function
open scoped Classical

variable {Λ T : Finset Site} {hT : T ⊆ Λ}

private theorem first_layer_step (i : FoldIndex hT) (z : LayerHalf i.val.1.1)
    (hz : z.2 = true) (hin : (cross z.1.val.val).1 ∈ Λ) :
    ((layerDiagram i).step z).2 = true ∧
    ((layerDiagram i).step z).1.val.val = partialPair i.val.1.2 (cross z.1.val.val) := by
  rcases z with ⟨p,b⟩
  change b = true at hz
  subst b
  change (layerPair i (layerRev (p,true))).2 = true ∧
    (layerPair i (layerRev (p,true))).1.val.val = _
  rw [layerRev_inside (p,true) hin]
  exact ⟨rfl,rfl⟩

def linkIndex (i : FoldIndex hT) (z : Link i) : Index := z.val.val.1.val.val.2

theorem linkIndex_injective (i : FoldIndex hT) {x : ↥Λ}
    (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) : Injective (linkIndex i) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  have ha : a.val.val.2 = true := a.property.1
  have hb : b.val.val.2 = true := b.property.1
  exact Prod.ext (Subtype.ext (Subtype.ext
    (Prod.ext ((tip_site i hall a.val).trans (tip_site i hall b.val).symm) h))) (ha.trans hb.symm)

theorem escapes_of_link (x : ↥Λ) (hx : x.val ∉ T) (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T)
    (i : FoldIndex hT) (z : Link i) : Escapes x i.val.1.1 i.val.1.2 (linkIndex i z) := by
  let G := layerDiagram i
  let q (k : ℕ) := G.step^[k] z.val.val
  let f := fun p => partialPair i.val.1.2 (cross p)
  let p (k : ℕ) := f^[k] (x.val,linkIndex i z)
  have hxz := tip_site i hall z.val
  have hb : bond z.val.val.1.val = boxSideBond x (linkIndex i z).1 := by
    apply Subtype.ext
    change sideBond z.val.val.1.val.val.1 (linkIndex i z).1 = sideBond x.val (linkIndex i z).1
    rw [hxz]
  have hj := index_lt z.val.val.1.val
  rw [hb] at hj
  have hi (k : ℕ) (hk : 0 < k) (hl : k < G.length z.val) : (q k).1.val.val.1 ≠ x.val := by
    intro he
    apply G.interior z.val hk hl
    exact (layer_tip_iff i (q k)).mpr (he.symm ▸ hx)
  by_contra hn
  have hwalk (m : ℕ) (hm : m ≤ G.length z.val) :
      (q m).2 = true ∧ (q m).1.val.val = p m := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => exact ⟨z.property.1,Prod.ext hxz rfl⟩
      | succ m =>
        obtain ⟨hl,he⟩ := ih m (Nat.lt_succ_self _) (by omega)
        have hin : (cross (q m).1.val.val).1 ∈ Λ := by
          rw [he]
          by_contra hout
          apply hn
          refine ⟨hj,m+1,Nat.succ_pos _,?_,?_⟩
          · change (p (m+1)).1 ∉ Λ
            rw [show p (m+1) = f (p m) from iterate_succ_apply' _ _ _]
            exact hout
          · intro k hk hkm
            change (p k).1 ≠ x.val
            rw [← (ih k hkm (by omega)).2]
            exact hi k hk (hkm.trans_le hm)
        have hs := first_layer_step i (q m) hl hin
        rw [show q (m+1) = G.step (q m) from iterate_succ_apply' _ _ _,
          show p (m+1) = f (p m) from iterate_succ_apply' _ _ _,← he]
        exact hs
  exact z.property.2 (hwalk _ le_rfl).1

theorem fourEscapes_of_link (hT : T ⊆ Λ) (x : ↥Λ) (hx : x.val ∉ T)
    (hall : ∀ z : ↥Λ, z ≠ x → z.val ∈ T) (i : FoldIndex hT)
    (h : 4 ≤ Fintype.card (Link i)) : FourEscapes x i.val.1.1 i.val.1.2 :=
  fourEscapes_of_family x i.val.1.1 i.val.1.2 h (linkIndex i) (linkIndex_injective i hall)
    (escapes_of_link x hx hall i)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Segment
end
