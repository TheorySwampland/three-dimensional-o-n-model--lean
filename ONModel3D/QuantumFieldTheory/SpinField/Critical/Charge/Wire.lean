module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Partition

/-! Contraction of disjoint pairs of variables. One derivative along the
sum of the two coordinate vectors chooses exactly one end of each pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

variable {ι : Type} [DecidableEq ι] {τ : ι ↪ ι} {R s : Finset ι} {i : ι}

theorem sum_insert_powerset {A : Type} [AddCommMonoid A] (hi : i ∉ R) (F : Finset ι → A) :
    (∑ t ∈ (insert i R).powerset, F t) =
      (∑ t ∈ R.powerset, F t) + ∑ t ∈ R.powerset, F (insert i t) := by
  have hp : ({i} : Finset ι).powerset = {∅,{i}} := by
    change (insert i (∅ : Finset ι)).powerset = _
    rw [Finset.powerset_insert]
    simp
  have hd : Disjoint ({i} : Finset ι) R := Finset.disjoint_singleton_left.mpr hi
  rw [← Finset.singleton_union,sum_split hd,hp,Finset.sum_pair (show ∅ ≠ ({i} : Finset ι) by simp)]
  simp [Finset.singleton_union]

def wire (τ : ι ↪ ι) (i : ι) : ι → ℝ :=
  fun j => (if j = τ i then 1 else 0) + (if j = i then 1 else 0)

theorem wire_nonneg (τ : ι ↪ ι) (i : ι) : 0 ≤ wire τ i := by
  intro j
  change 0 ≤ _
  unfold wire
  split_ifs <;> norm_num

def directions (τ : ι ↪ ι) (R : Finset ι) : List (ι → ℝ) := R.toList.map (wire τ)

@[simp] theorem length_directions (τ : ι ↪ ι) (R : Finset ι) :
    (directions τ R).length = R.card := by simp [directions]

theorem directions_nonneg (τ : ι ↪ ι) (R : Finset ι) : ∀ a ∈ directions τ R, 0 ≤ a := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact wire_nonneg τ i

variable [Fintype ι]

theorem diff_wire (w : Poly ι) (h : i ∉ s) (h' : τ i ∉ s) :
    diff (wire τ i) w s = w (insert (τ i) s) + w (insert i s) := by
  simp only [diff,wire,add_mul,ite_mul,Finset.sum_add_distrib,one_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [part,h,h']

theorem mix_wire_list (w : Poly ι) (l : List ι) (hl : l.Nodup)
    (hd : Disjoint l.toFinset (l.toFinset.map τ))
    (h : Disjoint s l.toFinset) (h' : Disjoint s (l.toFinset.map τ)) :
    mix (l.map (wire τ)) w s =
      ∑ t ∈ l.toFinset.powerset, w ((l.toFinset \ t).map τ ∪ (s ∪ t)) := by
  induction l generalizing s with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ l.toFinset := by simpa using hl.1
    have hi' : τ i ∉ l.toFinset.map τ := by simpa using hi
    simp only [List.toFinset_cons,Finset.map_insert,Finset.disjoint_insert_left,
      Finset.disjoint_insert_right] at hd h h'
    rw [List.map_cons,mix_cons,diff_wire _ h.1 h'.1]
    rw [ih hl.2 hd.2.2 (Finset.disjoint_insert_left.mpr ⟨(fun h => hd.1 (Finset.mem_insert_of_mem h)),h.2⟩)
        (Finset.disjoint_insert_left.mpr ⟨hi',h'.2⟩),
      ih hl.2 hd.2.2 (Finset.disjoint_insert_left.mpr ⟨hi,h.2⟩)
        (Finset.disjoint_insert_left.mpr ⟨hd.2.1,h'.2⟩)]
    rw [List.toFinset_cons,sum_insert_powerset hi]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_of_notMem _ ht',Finset.map_insert,Finset.insert_union,
        Finset.insert_union,Finset.union_insert]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have ht' : i ∉ l.toFinset \ t := fun h => hi (Finset.mem_sdiff.mp h).1
      rw [Finset.insert_sdiff_insert,Finset.sdiff_insert,Finset.erase_eq_of_notMem ht']
      simp only [Finset.insert_union,Finset.union_insert]

theorem mix_wire (w : Poly ι) (hd : Disjoint R (R.map τ))
    (h : Disjoint s R) (h' : Disjoint s (R.map τ)) :
    mix (directions τ R) w s = ∑ t ∈ R.powerset, w ((R \ t).map τ ∪ (s ∪ t)) := by
  simpa [directions] using mix_wire_list (τ := τ) (s := s) w R.toList R.nodup_toList
    (by simpa using hd) (by simpa using h) (by simpa using h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
