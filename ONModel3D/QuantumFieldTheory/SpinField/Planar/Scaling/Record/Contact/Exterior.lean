module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Outer

/-! The geometric exterior test reads just the two strict prefixes.
It is unaffected by replacing the entire path between the first and
last entrance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Bridge

variable {I : Type} {D : I → Prop} {x y : I}

private theorem left_part (p v : List I) (ho : ∀ a ∈ p, ¬ D a) (hy : D y) :
    (∃ i : Fin (p ++ y :: v).length, (p ++ y :: v).get i = x ∧
      ∀ k ≤ i, ¬ D ((p ++ y :: v).get k)) ↔ x ∈ p := by
  have hl : p.length < (p ++ y :: v).length := by simp
  constructor
  · rintro ⟨i,hi,hh⟩
    have hu : i.val < p.length := by
      by_contra! he
      have h := hh ⟨p.length,hl⟩ he
      simp [List.get_eq_getElem,List.getElem_append_right,hy] at h
    rw [List.get_eq_getElem,List.getElem_append_left hu] at hi
    exact hi ▸ List.getElem_mem hu
  intro hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  refine ⟨⟨i,hi.trans hl⟩,?_,fun k hk => ?_⟩
  · simpa only [List.get_eq_getElem,List.getElem_append_left hi] using he
  · have hu : k.val < p.length := lt_of_le_of_lt hk hi
    rw [List.get_eq_getElem,List.getElem_append_left hu]
    exact ho _ (List.getElem_mem hu)

private theorem right_part (p v : List I) (ho : ∀ a ∈ v, ¬ D a) (hy : D y) :
    (∃ i : Fin (p ++ y :: v).length, (p ++ y :: v).get i = x ∧
      ∀ k ≥ i, ¬ D ((p ++ y :: v).get k)) ↔ x ∈ v := by
  have hl : p.length < (p ++ y :: v).length := by simp
  have he (k : Fin (p ++ y :: v).length) (hk : p.length < k.val) :
      (p ++ y :: v).get k = v[k.val - p.length - 1]'(by
        have h := k.isLt
        simp only [List.length_append,List.length_cons] at h
        omega) := by
    rw [List.get_eq_getElem,List.getElem_append_right hk.le]
    rw [List.getElem_cons,dite_eq_right (show k.val - p.length ≠ 0 by omega)]
  constructor
  · rintro ⟨i,hi,hh⟩
    have hu : p.length < i.val := by
      by_contra! hg
      have h := hh ⟨p.length,hl⟩ hg
      simp [List.get_eq_getElem,List.getElem_append_right,hy] at h
    rw [he i hu] at hi
    exact hi ▸ List.getElem_mem _
  intro hx
  obtain ⟨i,hi,hx'⟩ := List.mem_iff_getElem.mp hx
  have hu : p.length + (i+1) < (p ++ y :: v).length := by simp [hi]
  refine ⟨⟨p.length + (i+1),hu⟩,?_,fun k hk => ?_⟩
  · rw [he _ (by simp)]
    simpa using hx'
  · change p.length + (i+1) ≤ k.val at hk
    rw [he k (by omega)]
    exact ho _ (List.getElem_mem _)

variable {p q : Prefix D} {w : List I}

private theorem outside (h : Middle p q w) (x : I) :
    (∃ i : Fin (splice p q w).length, (splice p q w).get i = x ∧
      ((∀ k ≤ i, ¬ D ((splice p q w).get k)) ∨
        (∀ k ≥ i, ¬ D ((splice p q w).get k)))) ↔ x ∈ p.val.1 ++ q.val.1 := by
  simp only [and_or_left,exists_or,List.mem_append]
  apply or_congr
  · obtain ⟨v,hv⟩ := h.1
    let F (s : List I) := ∃ i : Fin s.length, s.get i = x ∧ ∀ k ≤ i, ¬ D (s.get k)
    change F (splice p q w) ↔ _
    rw [show splice p q w = p.val.1 ++ p.val.2 :: (v ++ q.val.1.reverse) by
      simp [splice,hv]]
    exact left_part _ _ p.property.2.1 p.property.1
  · obtain ⟨v,hv⟩ := h.2
    have hw : w = v.reverse ++ [q.val.2] := by
      rw [← List.reverse_reverse w,hv,List.reverse_cons]
    let F (s : List I) := ∃ i : Fin s.length, s.get i = x ∧ ∀ k ≥ i, ¬ D (s.get k)
    change F (splice p q w) ↔ _
    rw [show splice p q w = (p.val.1 ++ v.reverse) ++ q.val.2 :: q.val.1.reverse by
      simp [splice,hw]]
    exact (right_part (x := x) (p.val.1 ++ v.reverse) q.val.1.reverse
      (fun _ ha => q.property.2.1 _ (List.mem_reverse.mp ha)) q.property.1).trans List.mem_reverse

variable {N : ℕ}

@[expose] def disk (N : ℕ) (z : Site) (R : ℝ) (a : ↥(box N)) : Prop :=
  dist a.val z ≤ R

@[expose] def exposed {D : ↥(box N) → Prop} (p q : Prefix D) : Set Site :=
  {x | ∃ a ∈ p.val.1 ++ q.val.1, a.val = x}

theorem outer_splice (z : Site) (R : ℝ) (e : Site × Site) {p q : Prefix (disk N z R)}
    {w : List ↥(box N)} (h : Middle p q w) :
    outer z R (e,splice p q w) = exposed p q := by
  ext x
  simp only [outer,exposed,Set.mem_ofPred_eq,Index,site]
  constructor
  · rintro ⟨i,hi,ho⟩
    refine ⟨_,(outside h _).mp ⟨i,rfl,?_⟩,hi⟩
    simpa only [disk,not_le] using ho
  rintro ⟨a,ha,hx⟩
  obtain ⟨i,hi,ho⟩ := (outside h _).mpr ha
  refine ⟨i,(congrArg Subtype.val hi).trans hx,?_⟩
  simpa only [disk,not_le] using ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
