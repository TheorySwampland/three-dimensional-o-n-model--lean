module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price.Translate

/-! A cut induced by the physical mirror. Both groups can be charged at separate prices at
their original positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price

open Finset

open Cumulant.Count (fullPrice)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Merge (Region shares Offset)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → Site} {A : Finset ι} {L M : ℝ}
  {p : ℤ} {g : ℕ}

/-- A designated set of ends lies in front of the plane, the others behind it. -/
def Plane (p : ℤ) (g : ℕ) (x : ι → Site) (A : Finset ι) : Prop :=
  (∀ i ∈ A, p + g ≤ x i 0) ∧ ∀ i ∉ A, x i 0 ≤ p - g

def sides (A : Finset ι) (i : ι) : List (Finset ι) := [if i ∈ A then A else Aᶜ]

theorem shares_iff (i j : ι) : shares (sides A) i j ↔ (i ∈ A ↔ j ∈ A) := by
  by_cases hi : i ∈ A <;> simp [shares,sides,hi]

theorem Plane.region (h : Plane p g x A) (hg : ⌊L/M⌋₊ ≤ g) :
    Region M L x (sides A) := by
  have ht := (univ.image (fun i => 2*x i 0)).finite_toSet
  obtain ⟨u,hu⟩ := ht.bddAbove
  obtain ⟨v,hv⟩ := ht.bddBelow
  have h₁ (i) : 2*x i 0 ≤ u := hu (mem_image_of_mem _ (mem_univ i))
  have h₂ (i) : v ≤ 2*x i 0 := hv (mem_image_of_mem _ (mem_univ i))
  refine ⟨fun _ => by simp [sides],fun i U hU => ?_,fun i U hU => ?_⟩
  · by_cases hi : i ∈ A <;> simp [sides,hi] at hU <;> simp [hU,hi]
  · by_cases hi : i ∈ A
    · simp [sides,hi] at hU
      subst U
      refine ⟨subset_univ _,.axis 0,.inl ⟨0,rfl⟩,2*(p+g),max u (2*(p+g)),le_max_right _ _,
        fun j hj => ?_,fun j hj => ?_⟩
      · exact ⟨mul_le_mul_of_nonneg_left (h.1 j hj) (by decide),(h₁ j).trans (le_max_left _ _)⟩
      · have h₃ := h.2 j (mem_sdiff.1 hj).2
        left
        change 2*x j 0 + 4 * (0:ℕ) + _ ≤ _
        omega
    · simp [sides,hi] at hU
      subst U
      refine ⟨subset_univ _,.axis 0,.inl ⟨0,rfl⟩,min v (2*(p-g)),2*(p-g),min_le_right _ _,
        fun j hj => ?_,fun j hj => ?_⟩
      · exact ⟨(min_le_left _ _).trans (h₂ j), mul_le_mul_of_nonneg_left (h.2 j (mem_compl.1 hj))
          (by decide)⟩
      · have h₃ := h.1 j (by simpa using (mem_sdiff.1 hj).2)
        right
        change _ ≤ 2*x j 0
        omega

/-- Translate the positive side out of the range of all nine projection tests. -/
theorem plane_offset (A : Finset ι) (x : ι → Site) (L : ℝ) :
    ∃ y, Offset (3*L) x y (sides A) ∧
      fullPrice L (fun i : ↥A => y i) = fullPrice L (fun i : ↥A => x i) ∧
      fullPrice L (fun i : ↥(Aᶜ) => y i) = fullPrice L (fun i : ↥(Aᶜ) => x i) := by
  obtain ⟨T,ht⟩ := bounded x
  let χ := fun i => if i ∈ A then (1:ℤ) else 0
  have hχ (i j : ι) : shares (sides A) i j ↔ χ i = χ j := by
    rw [shares_iff]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [χ,hi,hj]
  refine ⟨_,Merge.offset_spec hχ ht (3*L),?_,?_⟩
  · exact (congrArg (fullPrice L) (funext fun i : ↥A => by
      show (x + Merge.offset (3*L) T χ) i = x i + (((⌈3*L⌉₊:ℤ)+2*T)*1) • ray
      simp only [Pi.add_apply, Merge.offset, χ, ite_eq_left i.2])).trans (price_translate _ _ _)
  · refine congrArg (fullPrice L) (funext fun i => ?_)
    simp [Merge.offset, χ, mem_compl.1 i.2]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Price
end
