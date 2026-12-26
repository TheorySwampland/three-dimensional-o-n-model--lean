module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Side

/-! Splitting the product of cumulants into one positive factor on each side of the mirror. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

open Cumulant.Count (kernel)

variable [Fintype ι] {g : ℕ} {p : ℤ} {π : Finpartition D} {x : ι → Site}

/-- A one-sided part must contain a coarse endpoint. -/
def Allowed (π : Finpartition D) (A C : Finset ι) : Prop :=
  ∀ P ∈ π.parts, 2 ≤ #P ∧ ((P ⊆ A ∨ Disjoint P A) → ∃ i ∈ P, i ∈ C)

/-- Two sets of physical positions with a common gap. -/
def Gap (D A : Finset ι) (p : ℤ) (g : ℕ) (x : ι → Site) : Prop :=
  ∀ i ∈ D, (i ∈ A → p + g ≤ x i 0) ∧ (i ∉ A → x i 0 ≤ p - g)

/-- Unscaled cumulants appearing at the given partition. -/
def term (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (π : Finpartition D)
    (x : ι → Site) : ℝ :=
  ∏ P ∈ π.parts, kernel i j ν (fun t : ↥P => x t)

omit [Fintype ι] in
theorem Gap.plane (h : Gap D A p g x) {P : Finset ι} (hP : P ⊆ D) :
    Price.Plane p g (fun t : ↥P => x t) (cutTo A P) :=
  ⟨fun t ht => (h _ (hP t.2)).1 (mem_coarse.1 ht),
    fun t ht => (h _ (hP t.2)).2 (mt mem_coarse.2 ht)⟩

omit [Fintype ι] in
theorem Allowed.coarse (h : Allowed π A C) {P : Finset ι} (hP : P ∈ π.parts)
    (he : cutTo A P = ∅ ∨ cutTo A P = univ) : (cutTo C P).Nonempty := by
  have h₁ : P ⊆ A ∨ Disjoint P A := by
    rcases he with he | he
    · exact .inr (disjoint_left.2 fun i hi hi' => by
        have : (⟨i,hi⟩ : ↥P) ∈ cutTo A P := mem_coarse.2 hi'
        rw [he] at this
        exact notMem_empty _ this)
    · exact .inl fun i hi => (mem_coarse (a := (⟨i,hi⟩ : ↥P))).1 (by rw [he]; exact mem_univ _)
  obtain ⟨i,hi,hc⟩ := (h P hP).2 h₁
  exact ⟨⟨i,hi⟩,mem_coarse.2 hc⟩

theorem Input.term_le (h : Input i j ν n W g B Y) (hd : #D ≤ n)
    (hπ : Allowed π A C) (hx : Gap D A p g x) :
    |term i j ν π x| ≤ sidePrice i j ν n W Y π A C (side D A x) *
      sidePrice i j ν n W Y π Aᶜ C (side D Aᶜ x) := by
  rw [term, ← prod_coe_sort π.parts, abs_prod, sidePrice, sidePrice, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun P _ => ?_
  have hP := π.subset P.2
  have h₁ := h.point p ↥P.1 (by rw [Fintype.card_coe]; exact (hπ P.1 P.2).1)
    (by rw [Fintype.card_coe]; exact (card_le_card hP).trans hd)
    (fun t => x t) (cutTo A P.1) (cutTo C P.1) (hx.plane hP) (hπ.coarse P.2)
  rw [← coarse_compl] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
