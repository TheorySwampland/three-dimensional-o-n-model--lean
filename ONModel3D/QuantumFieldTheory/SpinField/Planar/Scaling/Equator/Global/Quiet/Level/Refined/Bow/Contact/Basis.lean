module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Joint

/-! Assemble a short list of supporting circles, permitting
coincident entries only when the entire circle coincides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Set Metric Real
open scoped Classical

abbrev Mark := ℂ × ℝ
abbrev ListOfCircles := Finset Mark

def carrier (K : ListOfCircles) := ⋃ i ∈ K, sphere i.1 i.2

def Good (i : Mark) := ‖i.1‖ ≤ 1 ∧ 1/20 ≤ i.2 ∧ i.2 ≤ 1
def Split (w : ℝ) (i j : Mark) := i = j ∨ w^3 ≤ dist i j

structure Basis (w : ℝ) (n : ℕ) (K : ListOfCircles) : Prop where
  count : K.card ≤ n
  marks : ∀ i ∈ K, Good i
  separate : ∀ i ∈ K, ∀ j ∈ K, Split w i j

variable {w : ℝ} {i j : Mark} {n : ℕ} {K : ListOfCircles} {X Y R : Set ℂ}

theorem Split.symm (h : Split w i j) : Split w j i :=
  h.imp Eq.symm (fun he => he.trans_eq (dist_comm ..))

theorem Split.by_center (h : w^3 ≤ dist i.1 j.1) : Split w i j :=
  .inr (h.trans (by rw [Prod.dist_eq]; exact le_max_left ..))

theorem Split.by_size (h : w^3 ≤ j.2-i.2) : Split w i j := by
  right
  rw [Prod.dist_eq,Real.dist_eq,abs_sub_comm]
  exact le_max_of_le_right (h.trans (le_abs_self _))

theorem Basis.one (he : Good i) : Basis w 1 {i} := by
  refine ⟨by simp,?_,?_⟩
  · simpa using he
  simp [Split]

theorem Basis.add (h : Basis w n K) (he : Good i) (hs : ∀ j ∈ K, Split w i j) :
    Basis w (n+1) (insert i K) := by
  refine ⟨(Finset.card_insert_le ..).trans (Nat.add_le_add_right h.count _),?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact he
    exact h.marks j hj
  intro a ha b hb
  rcases Finset.mem_insert.mp ha with h₁|h₁ <;> rcases Finset.mem_insert.mp hb with h₂|h₂
  · exact .inl (h₁.trans h₂.symm)
  · rw [h₁]; exact hs b h₂
  · rw [h₂]; exact (hs a h₁).symm
  exact h.separate _ h₁ _ h₂

theorem cover {x : ℂ} {r : ℝ} (hi : (x,r) ∈ K) : sphere x r ⊆ carrier K :=
  fun _ hx => mem_iUnion₂.mpr ⟨_,hi,hx⟩

theorem Basis.rim (h : Basis w n K) (hn : n ≤ 12) (hx : frontier X ⊆ carrier K)
    (hy : frontier Y ⊆ carrier K) (hr : frontier R ⊆ carrier K) :
    Fan.RimSet w X Y R :=
  ⟨K,h.count.trans hn,union_subset (union_subset hx hy) hr,h.marks,
    fun i hi j hj hne => (h.separate i hi j hj).resolve_left hne⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
