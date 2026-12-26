module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Run

/-! Order the touched columns, placing a mixed block just after the first column it
meets. The untouched columns are a single source for the symmetrized tensor power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition

abbrev Slot (m b : ℕ) := Fin m × Fin b

variable {m b : ℕ} {A : Finset (Slot m b)}

/-- The columns meeting at least one mixed block. -/
def hit (A : Finset (Slot m b)) := A.image Prod.fst

theorem touched {a : Slot m b} (ha : a ∈ A) : a.1 ∈ hit A :=
  mem_image_of_mem _ ha

def free (A : Finset (Slot m b)) := univ.filter fun a : Slot m b => a.1 ∉ hit A

theorem mem_free {a : Slot m b} : a ∈ free A ↔ a.1 ∉ hit A := by simp [free]

theorem free_sub : free A ⊆ Aᶜ :=
  fun _ ha => mem_compl.mpr fun hm => mem_free.mp ha (touched hm)

abbrev Node (π : Finpartition A) := ↥(hit A) ⊕ ↥π.parts ⊕ Bool

variable (π : Finpartition A)

/-- The touched columns and mixed blocks, the untouched columns, and the final
mean table are the vertices of the contraction. -/
def sites : Node π → Finset (Slot m b)
  | .inl i => univ.filter fun a => a.1 = i.val
  | .inr (.inl B) => B.val
  | .inr (.inr false) => free A
  | .inr (.inr true) => Aᶜ

def first (B : ↥π.parts) : Slot m b :=
  Classical.choose (B.val.exists_min_image (fun a => a.1.val) (π.nonempty_of_mem_parts B.property))

theorem first_mem (B : ↥π.parts) : first π B ∈ B.val :=
  (Classical.choose_spec (B.val.exists_min_image (fun a => a.1.val)
    (π.nonempty_of_mem_parts B.property))).1

theorem first_le (B : ↥π.parts) {a : Slot m b} (ha : a ∈ B.val) :
    (first π B).1.val ≤ a.1.val :=
  (Classical.choose_spec (B.val.exists_min_image (fun a => a.1.val)
    (π.nonempty_of_mem_parts B.property))).2 a ha

def time : Node π → ℕ
  | .inl i => 2*i.val.val
  | .inr (.inl B) => 2*(first π B).1.val+1
  | .inr (.inr false) => 0
  | .inr (.inr true) => 2*m+2

theorem pair_hit {a : Slot m b} {B : ↥π.parts} (ha : a ∈ B.val)
    {i : ↥(hit A)} (he : i.val = a.1) (k : Node π) :
    a ∈ sites π k ↔ Sum.inl i = k ∨ Sum.inr (Sum.inl B) = k := by
  have hm := π.subset B.property ha
  rcases k with j | C | (_ | _)
  · simp [sites,Subtype.ext_iff,he]
  · simp only [sites,Sum.inl_ne_inr,false_or,Sum.inr.injEq,Sum.inl.injEq]
    exact ⟨fun h => Subtype.ext (π.eq_of_mem_parts B.property C.property ha h),fun h => h ▸ ha⟩
  · simp [sites,mem_free,touched hm]
  · simp [sites,hm]

theorem pair_other {a : Slot m b} (ha : a ∉ A) (i : Node π) :
    a ∈ sites π i ↔
      (∃ j : ↥(hit A), a.1 = j.val ∧ Sum.inl j = i) ∨
      (a.1 ∉ hit A ∧ .inr (.inr false) = i) ∨ .inr (.inr true) = i := by
  rcases i with j | B | (_ | _)
  · simp [sites]
  · have hb : a ∉ B.val := fun h => ha (π.subset B.property h)
    simp [sites,hb]
  · simp [sites,mem_free]
  · simp [sites,ha]

theorem pairs (a : Slot m b) :
    ∃ i j, time π i < time π j ∧ ∀ k, a ∈ sites π k ↔ i = k ∨ j = k := by
  by_cases ha : a ∈ A
  · obtain ⟨B,hB,h⟩ := π.exists_mem ha
    let B' : ↥π.parts := ⟨B,hB⟩
    let i : ↥(hit A) := ⟨a.1,touched ha⟩
    by_cases he : (first π B').1.val = a.1.val
    · refine ⟨.inl i,.inr (.inl B'),?_,pair_hit π (B := B') h rfl⟩
      simp [time,i,he]
    · refine ⟨.inr (.inl B'),.inl i,?_,fun k => (pair_hit π (i := i) (B := B') h rfl k).trans or_comm⟩
      have := first_le π B' h
      simp only [time,i]
      omega
  · by_cases hi : a.1 ∈ hit A
    · refine ⟨.inl ⟨a.1,hi⟩,.inr (.inr true),?_,fun k => ?_⟩
      · simp only [time]; omega
      · rw [pair_other π ha]
        simp only [hi,not_true,false_and,false_or]
        refine or_congr ⟨?_,fun he => ⟨_,rfl,he⟩⟩ Iff.rfl
        rintro ⟨j,he,rfl⟩
        exact congrArg _ (Subtype.ext he)
    · refine ⟨.inr (.inr false),.inr (.inr true),by simp [time],fun k => ?_⟩
      rw [pair_other π ha]
      have hj (j : ↥(hit A)) : a.1 ≠ j.val := fun h => hi (h ▸ j.property)
      simp [hj,hi]


theorem incoming_sub (i : Node π) : incoming (sites π) (time π) i ⊆ sites π i :=
  filter_subset _ _

theorem has_input (B : ↥π.parts) :
    ∃ a : ↥B.val, a.val ∈ incoming (sites π) (time π) (.inr (.inl B)) := by
  let a := first π B
  let i : ↥(hit A) := ⟨a.1,touched (π.subset B.property (first_mem π B))⟩
  refine ⟨⟨a,first_mem π B⟩,mem_filter.mpr ⟨first_mem π B,.inl i,?_,?_⟩⟩
  · exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · simp [time,i,a]

theorem has_output (B : ↥π.parts) (hB : ¬Within Prod.fst B.val) :
    ∃ a : ↥B.val, ¬a.val ∈ incoming (sites π) (time π) (.inr (.inl B)) := by
  have he : ∃ a ∈ B.val, a.1 ≠ (first π B).1 := by
    by_contra! he
    exact hB fun a ha b hb => (he a ha).trans (he b hb).symm
  obtain ⟨a,ha,he⟩ := he
  let i : ↥(hit A) := ⟨a.1,touched (π.subset B.property ha)⟩
  refine ⟨⟨a,ha⟩,fun h => ?_⟩
  obtain ⟨k,hk,ht⟩ := (mem_filter.mp h).2
  rcases (pair_hit π (B := B) (i := i) ha rfl k).mp hk with h₁ | h₁
  · have h₂ := first_le π B ha
    have h₃ : a.1.val ≠ (first π B).1.val := fun h => he (Fin.ext h)
    rw [← h₁] at ht
    simp only [time,i] at ht
    omega
  · rw [← h₁] at ht
    exact ht.false


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
