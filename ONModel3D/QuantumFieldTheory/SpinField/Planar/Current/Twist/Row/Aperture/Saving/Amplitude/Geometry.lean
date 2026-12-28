module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reading

/-! An intersection in a marked segment forces the whole subword
between the mark and that intersection to lie in the inner ball.
This excludes every point read after either first exit, even on
paths with repeated visits to the marked site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open Scaling.Record
open scoped Classical

variable {N : ℕ} {q a x y : Cell N} {u v w z : List (Cell N)} {L S : ℝ}
    {e f : Site × Site}

private theorem witness {D : Cell N → Prop} (h : q ∈ rest D u) :
    ∃ i j : Fin u.length, i ≤ j ∧ ¬ D (u.get i) ∧ u.get j = q := by
  induction u with
  | nil => simp [rest] at h
  | cons b u ih =>
    by_cases hb : D b
    · have hu : q ∈ rest D u := by simpa [rest,hb] using h
      obtain ⟨i,j,hij,hi,hj⟩ := ih hu
      exact ⟨i.succ,j.succ,Fin.succ_le_succ_iff.mpr hij,hi,hj⟩
    have hu : q ∈ b::u := by simpa [rest,hb] using h
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
    exact ⟨⟨0,by simp⟩,i,Nat.zero_le _,hb,hi⟩

private theorem inside {l : Contact.Leg N}
    (h : Contact.Inside x.val a.val q.val L l)
    (g : Fin (a::u).length → Contact.Index l)
    (hg : ∀ i, Contact.site l (g i) = ((a::u).get i).val)
    (ho : Monotone g ∨ Antitone g) :
    q ∉ rest (ball x.val L) (a::u) := by
  intro he
  obtain ⟨i,j,hij,hi,hj⟩ := witness he
  let b : Fin (a::u).length := ⟨0,by simp⟩
  have hb : b ≤ i := Nat.zero_le _
  have hb' : Contact.site l (g b) = a.val := hg b
  have hj' : Contact.site l (g j) = q.val := by rw [hg,hj]
  apply hi
  rw [ball,← hg]
  rcases ho with ho|ho
  · exact h _ _ _ (ho hb) (ho hij) (.inl hb') (.inr hj')
  exact h _ _ _ (ho hij) (ho hb) (.inr hj') (.inl hb')

private theorem tails (hu : u.head? = some a) (hv : v.head? = some a)
    (h : Contact.Inside x.val a.val q.val L (e,u.reverse ++ v.tail)) :
    q ∉ rest (ball x.val L) u ++ rest (ball x.val L) v := by
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hu
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hv
  rw [List.tail_cons] at h
  rw [List.mem_append,not_or]
  constructor
  · let g : Fin (a::u).length → Fin ((a::u).reverse ++ v).length :=
      fun i => ⟨(a::u).length - 1 - i.val,by simp only [List.length_append,List.length_reverse]; omega⟩
    apply inside h g
    · intro i
      have hi : (a::u).length - 1 - i.val < (a::u).reverse.length := by
        rw [List.length_reverse]
        omega
      simp only [Contact.site,List.get_eq_getElem,g,List.getElem_append_left hi]
      exact congrArg Subtype.val (List.getElem_eq_getElem_reverse i.isLt).symm
    exact .inr fun i j hij => Nat.sub_le_sub_left hij _
  rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
  let g : Fin (a::v).length → Fin (u.reverse ++ a::v).length :=
    fun i => ⟨i.val+u.reverse.length,by rw [List.length_append]; omega⟩
  apply inside h g
  · intro i
    exact congrArg Subtype.val (List.getElem_append_right' u.reverse i.isLt).symm
  exact .inl fun i j hij => Nat.add_le_add_right hij _

private theorem before_mem {D : Cell N → Prop} (h : q ∈ before D u) : q ∈ u ∧ D q := by
  induction u with
  | nil => simp [before] at h
  | cons b u ih =>
    by_cases hb : D b
    · have hc : q = b ∨ q ∈ before D u := by simpa [before,hb] using h
      rcases hc with rfl|hc
      · exact ⟨List.mem_cons_self,hb⟩
      exact ⟨List.mem_cons_of_mem _ (ih hc).1,(ih hc).2⟩
    simp [before,hb] at h

private theorem joined (hu : u.head? = some a) (hv : v.head? = some a)
    (h : q ∈ u ∨ q ∈ v) : q.val ∈ (u.reverse ++ v.tail).toFinset.image Subtype.val := by
  obtain ⟨u,rfl⟩ := List.head?_eq_some_iff.mp hu
  obtain ⟨v,rfl⟩ := List.head?_eq_some_iff.mp hv
  refine Finset.mem_image.mpr ⟨q,List.mem_toFinset.mpr ?_,rfl⟩
  simp at h ⊢
  tauto

private theorem from_tail {D : Cell N → Prop} (h : q ∈ rest D u ++ rest D v) :
    q ∈ u ∨ q ∈ v := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨_,j,_,_,hj⟩ := witness h
    exact .inl (List.mem_iff_get.mpr ⟨j,hj⟩)
  obtain ⟨_,j,_,_,hj⟩ := witness h
  exact .inr (List.mem_iff_get.mpr ⟨j,hj⟩)

private theorem from_before {D : Cell N → Prop} (h : q ∈ before D u ++ before D v) :
    (q ∈ u ∨ q ∈ v) ∧ D q := by
  rcases List.mem_append.mp h with h|h
  · exact ⟨.inl (before_mem h).1,(before_mem h).2⟩
  exact ⟨.inr (before_mem h).1,(before_mem h).2⟩

theorem clear_of_inside (hLS : L ≤ S)
    (hu : u.head? = some x) (hv : v.head? = some x)
    (hw : w.head? = some y) (hz : z.head? = some y)
    (h : Contact.Clear x.val y.val S L (e,u.reverse ++ v.tail) (f,w.reverse ++ z.tail)) :
    Clear (ball x.val L) (ball x.val S) u v w z := by
  constructor
  · intro q hq hc
    obtain ⟨hm,hd⟩ := from_before hc
    have hh := h q.val (Finset.mem_inter.mpr
      ⟨joined hu hv (from_tail hq),joined hw hz hm⟩) (le_trans (le_of_lt hd) hLS)
    exact tails hu hv hh.1 hq
  intro q hq hc
  obtain ⟨hm,hd⟩ := from_before hc
  have hh := h q.val (Finset.mem_inter.mpr
    ⟨joined hu hv hm,joined hw hz (from_tail hq)⟩) (le_of_lt hd)
  exact tails hw hz hh.2 hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
