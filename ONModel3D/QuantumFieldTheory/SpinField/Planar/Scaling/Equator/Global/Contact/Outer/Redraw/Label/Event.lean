module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Data.Fintype.Card

/-! # Finite labels in two event domains -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open MeasureTheory MeasurableSpace Set
open scoped Classical ENNReal symmDiff

variable {Ω : Type*}

structure Label (m : MeasurableSpace Ω) where
  size : ℕ
  read : Ω → Fin size
  measurable_fiber (i : Fin size) : MeasurableSet[m] (read ⁻¹' {i})

namespace Label

variable {m m₁ m₂ : MeasurableSpace Ω}

def constant (m : MeasurableSpace Ω) : Label m where
  size := 1
  read := fun _ => 0
  measurable_fiber i := by
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, show (fun _ : Ω => (0 : Fin 1)) ⁻¹' {0} = univ by ext; simp]
    exact @MeasurableSet.univ Ω m

def indicator (s : Set Ω) (hs : MeasurableSet[m] s) : Label m where
  size := 2
  read := fun x => if x ∈ s then 1 else 0
  measurable_fiber i := by
    by_cases h : i = 1
    · rw [h, show (fun x => if x ∈ s then (1 : Fin 2) else 0) ⁻¹' {1} = s by
        ext x; by_cases hx : x ∈ s <;> simp [hx]]
      exact hs
    have hi : i = 0 := by
      apply Fin.eq_of_val_eq
      have hh : i.val ≠ 1 := fun h' => h (Fin.eq_of_val_eq h')
      have hl := i.isLt
      omega
    rw [hi, show (fun x => if x ∈ s then (1 : Fin 2) else 0) ⁻¹' {0} = sᶜ by
      ext x; by_cases hx : x ∈ s <;> simp [hx]]
    exact hs.compl

def combine {K : Type*} [Fintype K] (a : K → Label m) : Label m where
  size := Fintype.card ((k : K) → Fin (a k).size)
  read := fun x => Fintype.equivFin _ (fun k => (a k).read x)
  measurable_fiber i := by
    let e := Fintype.equivFin ((k : K) → Fin (a k).size)
    have he : (fun x => e fun k => (a k).read x) ⁻¹' {i} =
        ⋂ k, (a k).read ⁻¹' {e.symm i k} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      rw [← e.eq_symm_apply]
      exact funext_iff
    rw [he]
    exact MeasurableSet.iInter fun k => (a k).measurable_fiber _

def select {K : Type*} [Fintype K] (a : K → Label m) (i : Fin (combine a).size) (k : K) :
    Fin (a k).size :=
  (Fintype.equivFin ((k : K) → Fin (a k).size)).symm i k

@[simp] theorem select_read {K : Type*} [Fintype K] (a : K → Label m) (x : Ω) (k : K) :
    select a ((combine a).read x) k = (a k).read x := by
  simp only [select, combine, Equiv.symm_apply_apply]

def event (a : Label m₁) (b : Label m₂) (s : Set (Fin a.size × Fin b.size)) : Set Ω :=
  (fun x => (a.read x,b.read x)) ⁻¹' s

theorem event_measurable (a : Label m₁) (b : Label m₂) (s : Set (Fin a.size × Fin b.size)) :
    MeasurableSet[m₁ ⊔ m₂] (event a b s) := by
  have he : event a b s =
      ⋃ i : s, (a.read ⁻¹' {i.val.1}) ∩ (b.read ⁻¹' {i.val.2}) := by
    ext x
    simp only [event, mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    refine ⟨fun hx => ⟨⟨_,hx⟩,rfl,rfl⟩, ?_⟩
    rintro ⟨i,h₁,h₂⟩
    have hi : (a.read x,b.read x) = i.val := Prod.ext h₁ h₂
    rw [hi]
    exact i.property
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  have hl : m₁ ≤ m₁ ⊔ m₂ := le_sup_left
  have hr : m₂ ≤ m₁ ⊔ m₂ := le_sup_right
  exact (hl _ (a.measurable_fiber i.val.1)).inter (hr _ (b.measurable_fiber i.val.2))

end Label

def Grid (m₁ m₂ : MeasurableSpace Ω) : Set (Set Ω) :=
  {s | ∃ (a : Label m₁) (b : Label m₂) (A : Set (Fin a.size × Fin b.size)), s = a.event b A}

variable {m₁ m₂ : MeasurableSpace Ω}

theorem grid_single_left {s : Set Ω} (hs : MeasurableSet[m₁] s) : s ∈ Grid m₁ m₂ := by
  refine ⟨Label.indicator s hs, Label.constant m₂, {x | x.1 = ⟨1, by change (1 : ℕ) < 2; decide⟩}, ?_⟩
  ext x
  change _ ↔ (if x ∈ s then (1 : Fin 2) else 0) = 1
  by_cases hx : x ∈ s <;> simp [hx]

theorem grid_single_right {s : Set Ω} (hs : MeasurableSet[m₂] s) : s ∈ Grid m₁ m₂ := by
  refine ⟨Label.constant m₁, Label.indicator s hs, {x | x.2 = ⟨1, by change (1 : ℕ) < 2; decide⟩}, ?_⟩
  ext x
  change _ ↔ (if x ∈ s then (1 : Fin 2) else 0) = 1
  by_cases hx : x ∈ s <;> simp [hx]

theorem grid_family {K : Type*} [Fintype K] (s : K → Set Ω) (hs : ∀ k, s k ∈ Grid m₁ m₂) :
    ∃ (a : Label m₁) (b : Label m₂) (S : K → Set (Fin a.size × Fin b.size)),
      ∀ k, s k = a.event b (S k) := by
  choose a b A h using hs
  refine ⟨Label.combine a, Label.combine b,
    fun k => (fun x => (Label.select a x.1 k, Label.select b x.2 k)) ⁻¹' A k, ?_⟩
  intro k
  rw [h k]
  ext x
  simp only [Label.event, mem_preimage, Label.select_read]

theorem grid_generate : m₁ ⊔ m₂ = generateFrom (Grid m₁ m₂) := by
  apply le_antisymm
  · exact sup_le (fun _ h => measurableSet_generateFrom (grid_single_left h))
      fun _ h => measurableSet_generateFrom (grid_single_right h)
  apply generateFrom_le
  rintro _ ⟨a,b,S,rfl⟩
  exact a.event_measurable b S

private theorem grid_ring : IsSetRing (Grid m₁ m₂) := by
  have htwo {s t : Set Ω} (hs : s ∈ Grid m₁ m₂) (ht : t ∈ Grid m₁ m₂) :
      ∃ (a : Label m₁) (b : Label m₂) (S T : Set (Fin a.size × Fin b.size)),
        s = a.event b S ∧ t = a.event b T := by
    let F : Bool → Set Ω := fun x => if x then s else t
    have hF (x : Bool) : F x ∈ Grid m₁ m₂ := by cases x <;> assumption
    obtain ⟨a,b,G,hG⟩ := grid_family F hF
    exact ⟨a,b,G true,G false,hG true,hG false⟩
  refine ⟨grid_single_left (@MeasurableSet.empty Ω m₁), ?_, ?_⟩
  · intro s t hs ht
    obtain ⟨a,b,S,T,rfl,rfl⟩ := htwo hs ht
    exact ⟨a,b,S ∪ T,rfl⟩
  · intro s t hs ht
    obtain ⟨a,b,S,T,rfl,rfl⟩ := htwo hs ht
    exact ⟨a,b,S \ T,rfl⟩

theorem grid_approx {μ : @Measure Ω (m₁ ⊔ m₂)} [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet[m₁ ⊔ m₂] s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ Grid m₁ m₂, μ (t ∆ s) < ε := by
  let _ : MeasurableSpace Ω := m₁ ⊔ m₂
  exact exists_measure_symmDiff_lt_of_generateFrom_isSetRing grid_ring
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      (grid_single_left (@MeasurableSet.univ Ω m₁)), by simp⟩ grid_generate hs hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
