module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Integer-coordinate cuts split finite families of tiles. A disjoint
closed rectangle can be kept entirely on the side of the remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid

open Recovery.Plane.Footprint.Exterior.Grid (Cell lower inset mem_inset)
open Recovery.Plane.Hole.Rectangle (coord mem_rectangle_coord LineSeparated)
open Recovery.Plane.Local (rectangle)
open Set Finset

private def below (s : Finset Cell) (j : Fin 2) (k : ℤ) : Finset Cell :=
  s.filter fun p => p j < k

private def above (s : Finset Cell) (j : Fin 2) (k : ℤ) : Finset Cell :=
  s.filter fun p => k ≤ p j

private theorem cut_partition (s : Finset Cell) (j : Fin 2) (k : ℤ) :
    below s j k ∪ above s j k = s ∧ Disjoint (below s j k) (above s j k) := by
  constructor
  · ext p
    by_cases hp : p j < k
    · simp [below,above,hp,not_le_of_gt hp]
    · simp [below,above,hp,le_of_not_gt hp]
  · apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (not_le_of_gt ((mem_filter.mp hp).2)) (mem_filter.mp hp').2

private theorem cut_low {l w : ℝ} (hl : 0 ≤ l) {s : Finset Cell} {j : Fin 2} {k : ℤ}
    {z : ℂ} (hz : z ∈ tiles l w (below s j k)) : coord z j ≤ (k:ℝ)*l-w := by
  obtain ⟨p,hp,hz⟩ := mem_tiles.mp hz
  have hi : p j < k := (mem_filter.mp hp).2
  have hc : (p j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (show p j+1 ≤ k by omega)
  have he : lower l p j+l ≤ (k:ℝ)*l := by
    simpa only [lower,add_mul,one_mul] using mul_le_mul_of_nonneg_right hc hl
  exact (mem_inset.mp hz j).2.trans (sub_le_sub_right he w)

private theorem cut_high {l w : ℝ} (hl : 0 ≤ l) {s : Finset Cell} {j : Fin 2} {k : ℤ}
    {z : ℂ} (hz : z ∈ tiles l w (above s j k)) : (k:ℝ)*l+w ≤ coord z j := by
  obtain ⟨p,hp,hz⟩ := mem_tiles.mp hz
  have hk : k ≤ p j := (mem_filter.mp hp).2
  have hc : (k:ℝ) ≤ (p j:ℝ) := by exact_mod_cast hk
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hc hl) w).trans (mem_inset.mp hz j).1

private theorem proper_parts {s p q : Finset Cell} (hu : p ∪ q = s) (hd : Disjoint p q)
    (hp : p.Nonempty) (hq : q.Nonempty) : p ⊂ s ∧ q ⊂ s := by
  have hp' : p ⊆ s := hu ▸ subset_union_left
  have hq' : q ⊆ s := hu ▸ subset_union_right
  obtain ⟨u,hu'⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hp',?_⟩,Finset.ssubset_iff_subset_ne.mpr ⟨hq',?_⟩⟩
  · intro h
    exact Finset.disjoint_left.mp hd (show v ∈ p by rw [h]; exact hq' hv) hv
  · intro h
    exact Finset.disjoint_left.mp hd hu' (show u ∈ q by rw [h]; exact hp' hu')

theorem tiles_split {l w : ℝ} (hl : 0 < l) (hw : 0 < w) {s : Finset Cell}
    (hs : 2 ≤ s.card) : ∃ p q : Finset Cell,
      p.Nonempty ∧ q.Nonempty ∧ p ⊂ s ∧ q ⊂ s ∧ p ∪ q = s ∧ Disjoint p q ∧
        LineSeparated (tiles l w p) (tiles l w q) := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hs
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have h : ∃ k : ℤ, (below s j k).Nonempty ∧ (above s j k).Nonempty := by
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · exact ⟨q j,⟨p,mem_filter.mpr ⟨hp,hlt⟩⟩,⟨q,mem_filter.mpr ⟨hq,le_rfl⟩⟩⟩
    · exact ⟨p j,⟨q,mem_filter.mpr ⟨hq,hlt⟩⟩,⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩⟩
  obtain ⟨k,hlo,hhi⟩ := h
  obtain ⟨hu,hd⟩ := cut_partition s j k
  have hpq := proper_parts hu hd hlo hhi
  refine ⟨_,_,hlo,hhi,hpq.1,hpq.2,hu,hd,j,(k:ℝ)*l,Or.inl ⟨?_,?_⟩⟩
  · intro z hz
    exact (cut_low hl.le hz).trans_lt (sub_lt_self _ hw)
  · intro z hz
    exact (lt_add_of_pos_right _ hw).trans_le (cut_high hl.le hz)

private theorem inset_gap {l w : ℝ} {p : Cell} {a b : ℂ} (hw : 2*w ≤ l)
    (hk : ∀ j, coord a j ≤ coord b j) (hd : Disjoint (inset l p w) (rectangle a b)) :
    ∃ j : Fin 2, lower l p j+l-w < coord a j ∨ coord b j < lower l p j+w := by
  by_contra h
  have hgap (j : Fin 2) :
      coord a j ≤ lower l p j+l-w ∧ lower l p j+w ≤ coord b j := by
    have hn := not_or.mp ((not_exists.mp h) j)
    exact ⟨le_of_not_gt hn.1,le_of_not_gt hn.2⟩
  let z : ℂ := ⟨max (lower l p 0+w) (coord a 0),max (lower l p 1+w) (coord a 1)⟩
  have hz (j : Fin 2) : coord z j = max (lower l p j+w) (coord a j) := by
    fin_cases j <;> rfl
  have hi : z ∈ inset l p w := by
    apply mem_inset.mpr
    intro j
    rw [hz]
    exact ⟨le_max_left _ _,max_le (by linarith only [hw]) (hgap j).1⟩
  have hr : z ∈ rectangle a b := by
    apply mem_rectangle_coord.mpr
    intro j
    rw [hz]
    exact ⟨le_max_right _ _,max_le (hgap j).2 (hk j)⟩
  exact Set.disjoint_left.mp hd hi hr

private theorem finish_cut {l w : ℝ} {s p q : Finset Cell} {K : Set ℂ}
    (hu : p ∪ q = s) (hd : Disjoint p q) (hp : p.Nonempty)
    (hline : LineSeparated (tiles l w p) (tiles l w q ∪ K)) :
    LineSeparated (tiles l w s) K ∨ ∃ p q : Finset Cell,
      p.Nonempty ∧ q.Nonempty ∧ p ⊂ s ∧ q ⊂ s ∧ p ∪ q = s ∧ Disjoint p q ∧
        LineSeparated (tiles l w p) (tiles l w q ∪ K) := by
  by_cases hq : q.Nonempty
  · have hpq := proper_parts hu hd hp hq
    exact Or.inr ⟨p,q,hp,hq,hpq.1,hpq.2,hu,hd,hline⟩
  have he : q = ∅ := not_nonempty_iff_eq_empty.mp hq
  subst q
  rw [Finset.union_empty] at hu
  subst s
  exact Or.inl (by simpa only [tiles_empty,empty_union] using hline)

/-- A disjoint rectangle either lies entirely across a line from the tiles,
or a cut leaves it with a proper nonempty remainder. -/
theorem tiles_split_or_line {l w : ℝ} (hl : 0 < l) (hw : 0 < w) {s : Finset Cell}
    (hs : s.Nonempty) {a b : ℂ} (hd : Disjoint (tiles l w s) (rectangle a b)) :
    LineSeparated (tiles l w s) (rectangle a b) ∨ ∃ p q : Finset Cell,
      p.Nonempty ∧ q.Nonempty ∧ p ⊂ s ∧ q ⊂ s ∧ p ∪ q = s ∧ Disjoint p q ∧
        LineSeparated (tiles l w p) (tiles l w q ∪ rectangle a b) := by
  by_cases hbox : ∀ j : Fin 2, coord a j ≤ coord b j
  swap
  · have he : rectangle a b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hbox fun j => ((mem_rectangle_coord.mp hz j).1).trans (mem_rectangle_coord.mp hz j).2
    left
    rw [he]
    obtain ⟨R,hR⟩ := (tiles_window l w s).bounded.exists_norm_le
    refine ⟨0,R+1,Or.inl ⟨?_,fun _ hz => hz.elim⟩⟩
    intro z hz
    exact ((le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans (hR z hz))).trans_lt
      (lt_add_of_pos_right _ zero_lt_one)
  by_cases hw' : 2*w ≤ l
  swap
  · left
    refine ⟨0,coord a 0-1,Or.inl ⟨?_,?_⟩⟩
    · intro z hz
      obtain ⟨p,_,hp⟩ := mem_tiles.mp hz
      obtain ⟨hlo,hhi⟩ := mem_inset.mp hp 0
      linarith only [hlo,hhi,lt_of_not_ge hw']
    · intro z hz
      exact (sub_lt_self _ zero_lt_one).trans_le (mem_rectangle_coord.mp hz 0).1
  obtain ⟨p,hp⟩ := hs
  have hdis : Disjoint (inset l p w) (rectangle a b) :=
    hd.mono_left (fun _ hz => mem_tiles.mpr ⟨p,hp,hz⟩)
  obtain ⟨j,hg|hg⟩ := inset_gap hw' hbox hdis
  · let k := p j+1
    have hb : (k:ℝ)*l-w < coord a j := by
      simpa only [k,lower,Int.cast_add,Int.cast_one,add_mul,one_mul] using hg
    have hwid : (k:ℝ)*l-w < (k:ℝ)*l+w := by linarith only [hw]
    obtain ⟨d,hlo,hhi⟩ := exists_between (lt_min hwid hb)
    obtain ⟨hu,hdis⟩ := cut_partition s j k
    have hn : (below s j k).Nonempty := ⟨p,mem_filter.mpr ⟨hp,by dsimp [k]; omega⟩⟩
    apply finish_cut hu hdis hn
    refine ⟨j,d,Or.inl ⟨fun z hz => (cut_low hl.le hz).trans_lt hlo,?_⟩⟩
    rintro z (hz|hz)
    · exact (hhi.trans_le (min_le_left _ _)).trans_le (cut_high hl.le hz)
    · exact (hhi.trans_le (min_le_right _ _)).trans_le (mem_rectangle_coord.mp hz j).1
  · let k := p j
    have hb : coord b j < (k:ℝ)*l+w := hg
    have hwid : (k:ℝ)*l-w < (k:ℝ)*l+w := by linarith only [hw]
    obtain ⟨d,hlo,hhi⟩ := exists_between (max_lt hwid hb)
    obtain ⟨hu,hdis⟩ := cut_partition s j k
    have hn : (above s j k).Nonempty := ⟨p,mem_filter.mpr ⟨hp,le_rfl⟩⟩
    apply finish_cut ((Finset.union_comm _ _).trans hu) hdis.symm hn
    refine ⟨j,d,Or.inr ⟨?_,fun z hz => hhi.trans_le (cut_high hl.le hz)⟩⟩
    rintro z (hz|hz)
    · exact (cut_low hl.le hz).trans_lt ((le_max_left _ _).trans_lt hlo)
    · exact ((mem_rectangle_coord.mp hz j).2).trans_lt ((le_max_right _ _).trans_lt hlo)

theorem inset_line {l w : ℝ} (hl : 0 < l) (hw : 0 < w) {p : Cell} {a b : ℂ}
    (hd : Disjoint (inset l p w) (rectangle a b)) :
    LineSeparated (inset l p w) (rectangle a b) := by
  have h : Disjoint (tiles l w {p}) (rectangle a b) := by rwa [tiles_singleton]
  rcases tiles_split_or_line hl hw (singleton_nonempty p) h with hline | hsplit
  · simpa only [tiles_singleton] using hline
  obtain ⟨q,_,hq,_,hq',_,_,_,_⟩ := hsplit
  have hc : q.card < ({p} : Finset Cell).card := card_lt_card hq'
  have hp : 0 < q.card := card_pos.mpr hq
  rw [Finset.card_singleton] at hc
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid
end
