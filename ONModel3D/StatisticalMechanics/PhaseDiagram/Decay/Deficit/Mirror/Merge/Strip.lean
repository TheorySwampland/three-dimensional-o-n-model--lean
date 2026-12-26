module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Reading

/-! A group of centers in a strip with room for the supports and the shifts on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

/-- The centers in `U` fit inside one strip, and all the others are separated from it by
the gap plus room for the two radii in projection. -/
def Strip (x : ι → Site) (D U : Finset ι) (r g : ℕ) : Prop :=
  U ⊆ D ∧ ∃ n : Normal, IsFace n ∧ ∃ a b : ℤ, a ≤ b ∧
    (∀ j ∈ U, a ≤ n.ht (x j) ∧ n.ht (x j) ≤ b) ∧
    (∀ j ∈ D \ U, n.ht (x j) + 4 * r + g ≤ a ∨ b + 4 * r + g ≤ n.ht (x j))

theorem Strip.reduce {g' : ℕ} (h : Strip x D U r g) (hg : g' ≤ g) : Strip x D U r g' := by
  obtain ⟨hs,n,hn,a,b,hab,hu,ht⟩ := h
  exact ⟨hs,n,hn,a,b,hab,hu,fun j hj => by have := ht j hj; omega⟩

/-- A simultaneous translation of another group by at most `s` costs at most `4s` of the gap. -/
theorem Strip.relocate {g' s : ℕ} (h : Strip x D U r g) (hs : g' + 4 * s ≤ g)
    (T : Finset ι) {z : Site} (hz : z ∈ Table.Smooth.box s) :
    Strip (relocate T z x) D U r g' := by
  obtain ⟨hU,n,hn,a,b,hab,hu,ht⟩ := h
  have h₁ : z ∈ ball 0 s := fun c => by
    rw [Pi.zero_apply, sub_zero]
    exact Cumulant.Model.mem_box.1 hz c
  have h₂ := ht_ball n h₁
  rw [map_zero] at h₂
  have h₃ (j : ι) : n.ht (x j) - 2 * s ≤ n.ht (Merge.relocate T z x j) ∧
      n.ht (Merge.relocate T z x j) ≤ n.ht (x j) + 2 * s := by
    rw [Merge.relocate]
    split
    · rw [map_add]
      omega
    · omega
  refine ⟨hU,n,hn,a-2*s,b+2*s,by omega,fun j hj => ?_,fun j hj => ?_⟩
  · have := hu j hj
    have h₄ := h₃ j
    omega
  · have := ht j hj
    have h₄ := h₃ j
    omega

/-- Partition the outside of a strip into the lower and upper groups, including all supports. -/
theorem Strip.sides (h : Strip x D U r g) :
    ∃ n : Normal, IsFace n ∧ ∃ a b : ℤ, a ≤ b ∧ ∃ L H : Finset ι, Disjoint L H ∧ L ∪ H = D \ U ∧
      (∀ j ∈ U, ball (x j) r ⊆ {y | a ≤ n.ht y ∧ n.ht y ≤ b}) ∧
      (∀ j ∈ L, ball (x j) r ⊆ {y | n.ht y ≤ a - g}) ∧
      (∀ j ∈ H, ball (x j) r ⊆ {y | b + g ≤ n.ht y}) := by
  obtain ⟨_,n,hn,a,b,hab,hu,ht⟩ := h
  let f := fun j => n.ht (x j) + 4 * r + g ≤ a
  refine ⟨n,hn,a-2*r,b+2*r,by omega, (D \ U).filter f, (D \ U).filter (fun j => ¬ f j),
    disjoint_left.2 (fun _ hi hj => (mem_filter.1 hj).2 (mem_filter.1 hi).2),
    filter_union_filter_not_eq _ _, ?_, ?_, ?_⟩
  · intro j hj y hy
    have h₁ := hu j hj
    have h₂ := ht_ball n hy
    simp only [Set.mem_ofPred_eq]
    omega
  · intro j hj y hy
    have h₁ : n.ht (x j) + 4 * r + g ≤ a := (mem_filter.1 hj).2
    have h₂ := ht_ball n hy
    change n.ht y ≤ _
    omega
  · intro j hj y hy
    have h₁ := (ht j (mem_filter.1 hj).1).resolve_left (mem_filter.1 hj).2
    have h₂ := ht_ball n hy
    change _ ≤ n.ht y
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
