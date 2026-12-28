module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Cut

/-! Disintegrate a complete word at its first and last entrance
to one region. The unread middle includes both entrance positions
and is allowed to be a singleton. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Bridge
open scoped ENNReal Classical

abbrev Prefix {I : Type} (D : I → Prop) := Bridge.Cut D (fun _ => True)

variable {I : Type} {D : I → Prop}

@[expose] def Starts (x : I) (w : List I) : Prop := ∃ v, w = x :: v

@[expose] def Middle (p q : Prefix D) (w : List I) : Prop :=
  Starts p.val.2 w ∧ Starts q.val.2 w.reverse

@[expose] def splice (p q : Prefix D) (w : List I) : List I :=
  p.val.1 ++ w ++ q.val.1.reverse

theorem Starts.mem {x : I} {w : List I} (h : Starts x w) : x ∈ w := by
  obtain ⟨v,rfl⟩ := h
  exact List.mem_cons_self

private theorem starts_append {x y : I} {w : List I} (h : Starts y w.reverse) (v : List I) :
    Starts x (w ++ v) ↔ Starts x w := by
  cases w with
  | nil => simp [Starts] at h
  | cons i t => simp [Starts]

variable [Fintype I]

private theorem front_cut (f : List I → ℝ≥0∞) (h : ∀ w, f w ≠ 0 → ∃ x ∈ w, D x) :
    (∑' w, f w) = ∑' p : Prefix D, ∑' v, if Starts p.val.2 v then f (p.val.1 ++ v) else 0 := by
  have he : ∀ w, f w ≠ 0 → Height.First D (fun _ => True) w := by
    intro w hw
    obtain ⟨x,hx,hd⟩ := h w hw
    exact Height.first_of_forall hx hd (fun _ _ => trivial)
  rw [Bridge.Cut.supported f he]
  refine tsum_congr fun p => ?_
  rw [tsum_list (f := fun v => if Starts p.val.2 v then f (p.val.1 ++ v) else 0)]
  rw [ite_eq_right (show ¬ Starts p.val.2 [] by simp [Starts]),zero_add]
  rw [Finset.sum_eq_single_of_mem p.val.2 (Finset.mem_univ _)]
  · simp [Bridge.Cut.word,Starts]
  intro i _ hi
  simp [hi,Starts]

theorem cut_both (f : List I → ℝ≥0∞) (h : ∀ w, f w ≠ 0 → ∃ x ∈ w, D x) :
    (∑' w, f w) = ∑' p : Prefix D, ∑' q : Prefix D, ∑' w,
      if Middle p q w then f (splice p q w) else 0 := by
  rw [front_cut f h]
  refine tsum_congr fun p => ?_
  let F (w : List I) := if Starts p.val.2 w.reverse then f (p.val.1 ++ w.reverse) else 0
  have hs (w : List I) (hw : F w ≠ 0) : ∃ x ∈ w, D x := by
    have hh : Starts p.val.2 w.reverse := by
      by_contra hn
      exact hw (ite_eq_right hn)
    exact ⟨p.val.2,List.mem_reverse.mp hh.mem,p.property.1⟩
  rw [← (List.reverse_involutive.toPerm _).tsum_eq]
  change (∑' w, F w) = _
  rw [front_cut F hs]
  refine tsum_congr fun q => ?_
  rw [← (List.reverse_involutive.toPerm _).tsum_eq]
  refine tsum_congr fun w => ?_
  change (if Starts q.val.2 w.reverse then F (q.val.1 ++ w.reverse) else 0) = _
  by_cases hh : Starts q.val.2 w.reverse
  · simp only [F,hh,ite_true,List.reverse_append,List.reverse_reverse,starts_append hh,
      Middle,and_true,splice,List.append_assoc]
  simp [hh,Middle]

theorem cut_le (D : I → Prop) (f : List I → ℝ≥0∞) :
    (∑' p : Prefix D, ∑' q : Prefix D, ∑' w,
      if Middle p q w then f (splice p q w) else 0) ≤ ∑' w, f w := by
  let F (w : List I) := if ∃ x ∈ w, D x then f w else 0
  have hh : ∀ w, F w ≠ 0 → ∃ x ∈ w, D x := fun _ h => by
    by_contra hn
    exact h (ite_eq_right hn)
  refine le_trans ?_ (tsum_le_tsum (f := F) (g := f) (fun w => by unfold F; split <;> simp))
  rw [cut_both F hh]
  refine tsum_le_tsum fun p => tsum_le_tsum fun q => tsum_le_tsum fun w => ?_
  by_cases hm : Middle p q w
  · have he : ∃ x ∈ splice p q w, D x :=
      ⟨p.val.2,List.mem_append_left _ (List.mem_append_right _ hm.1.mem),p.property.1⟩
    simp [F,he]
  simp [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
