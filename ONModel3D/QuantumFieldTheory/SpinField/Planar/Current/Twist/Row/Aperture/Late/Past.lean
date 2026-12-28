module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late.Census
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Outer

/-! A large excursion between two visits can be seen from each occurrence of the marked site, in at least one time direction. At any earlier cut the witness either starts in the prefix or reaches the distant sphere in the suffix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late

open Scaling.Record.Contact

variable {I : Type} {N : ℕ}

def Past (A B : I → Prop) (w : List I) : Prop :=
  ∃ s t : List I, w = s ++ t ∧ (∃ i ∈ s, A i) ∧ (∃ j ∈ t, B j)

variable {A B : I → Prop} {s t : List I}

theorem Past.append (h : Past A B s) (t : List I) : Past A B (s++t) := by
  obtain ⟨u,v,rfl,ha,j,hj,hb⟩ := h
  exact ⟨u,v++t,List.append_assoc ..,ha,j,List.mem_append_left t hj,hb⟩

theorem Past.split (h : Past A B (s++t)) :
    (∃ i ∈ s, A i) ∨ (∃ i ∈ t, B i) := by
  obtain ⟨u,v,he,⟨i,hi,ha⟩,j,hj,hb⟩ := h
  rcases List.append_eq_append_iff.mp he with ⟨w,_,rfl⟩|⟨w,rfl,_⟩
  · exact .inr ⟨j,List.mem_append_right w hj,hb⟩
  exact .inl ⟨i,List.mem_append_left w hi,ha⟩

variable [DecidableEq I]

theorem Past.suffix (h : Past A B s) (x : I) (t : List I) :
    t.count x ≤ tally x (Past A B) (s++t) := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t i ih =>
    rw [← List.append_assoc,tally_last,List.count_append]
    by_cases he : i=x
    · simp [he,h.append t,ih]
    simp [he,h.append t,ih]

theorem past_directed {w : List I} (x : I) (hx : ¬ B x)
    {i j k : Fin w.length} (hij : i < j) (hjk : j < k)
    (hi : A (w.get i)) (hj : B (w.get j)) (hk : A (w.get k)) :
    w.count x ≤ tally x (Past A B) w + tally x (Past A B) w.reverse := by
  let u := w.take j.val
  let v := w.drop (j.val+1)
  let a := w.get j
  have h₁ : w.get i ∈ u := List.mem_take_iff_getElem.mpr
    ⟨i.val,lt_min hij i.isLt,rfl⟩
  have h₂ : w.get k ∈ v := List.mem_drop_iff_getElem.mpr
    ⟨k.val-(j.val+1),by omega,by simp only [Nat.add_sub_of_le (by omega : j.val+1 ≤ k.val),List.get_eq_getElem]⟩
  have h₃ : Past A B (u++[a]) := ⟨u,[a],rfl,⟨_,h₁,hi⟩,a,List.mem_cons_self,hj⟩
  have h₄ : Past A B (v.reverse++[a]) := ⟨v.reverse,[a],rfl,
    ⟨_,List.mem_reverse.mpr h₂,hk⟩,a,List.mem_cons_self,hj⟩
  have hw : w = u++[a]++v := by
    unfold u a v
    rw [List.get_eq_getElem,List.take_append_getElem,List.take_append_drop]
  have hrev : w.reverse = v.reverse++[a]++u.reverse := by
    rw [hw,List.reverse_append,List.reverse_append,List.reverse_singleton,List.append_assoc]
  have ha : a ≠ x := fun he => hx (he ▸ (show B a from hj))
  have h₅ := h₃.suffix x v
  have h₆ := h₄.suffix x u.reverse
  rw [← hw] at h₅
  rw [← hrev,List.count_reverse] at h₆
  refine le_trans ?_ (Nat.add_le_add h₅ h₆)
  rw [hw,List.count_append,List.count_append]
  simp [ha,Nat.add_comm]

def history (x : Site) (r H : ℝ) : List ↥(box N) → Prop :=
  Past (fun i => dist i.val x ≤ r) (fun i => H ≤ dist i.val x)

theorem directed {e : Site × Site} {x : ↥(box N)} {r H : ℝ} {w : List ↥(box N)}
    (hr : 0 ≤ r) (hH : r < H) (h : Return x.val r H (e,w)) :
    @List.count _ instBEqOfDecidableEq x w ≤ tally x (history x.val r H) w + tally x (history x.val r H) w.reverse := by
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := h
  have hi' : i < j := lt_of_le_of_ne hij (by
    rintro rfl
    exact hH.not_ge (hj.trans hi))
  have hk' : j < k := lt_of_le_of_ne hjk (by
    rintro rfl
    exact hH.not_ge (hj.trans hk))
  exact past_directed (A := fun a : ↥(box N) => dist a.val x.val ≤ r)
    (B := fun a => H ≤ dist a.val x.val) x
    (by simpa using (not_le.mpr (hr.trans_lt hH))) hi' hk' hi hj hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Late
