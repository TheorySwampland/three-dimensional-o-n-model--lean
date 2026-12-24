module

public import MaximalCorrelation.Transfer
public import NonzeroQFT.HankelSpectrumMeasure

/-! Reflection positivity makes the sequence of reflected covariances of one
observable the moment sequence of a finite measure on the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsFiniteMeasure μ] {A : Set Site} {k : ℤ} {F : Configuration S → ℝ}

theorem pair_diff_twice (hμ : IsReflectionPositiveState μ) (hF : MemLp F 2 μ) :
    hankelDiff (hankelDiff (n.pair μ k F F)) =
      n.pair μ k (F - F ∘ translate n.v) (F - F ∘ translate n.v) := by
  have hT : MemLp (F ∘ translate n.v) 2 μ := hF.comp_measurePreserving (hμ.stationary n.v)
  funext j
  rw [n.pair_sub_self hμ k hF hT,n.pair_translate_right,n.pair_translate_left hμ k hF hF,
    n.pair_translate_right,n.pair_translate_left hμ k hF hF]
  rfl

/-- All alternating differences of the reflected covariances are nonnegative. -/
theorem pair_completely_monotone (hμ : IsReflectionPositiveState μ) (m : ℕ) :
    ∀ {A : Set Site} {F : Configuration S → ℝ}, A.Finite → A ⊆ {x | k ≤ n.ht x} →
      IsLocalL2 μ A F → ∀ j, 0 ≤ (hankelDiff^[m]) (n.pair μ k F F) j := by
  induction m using Nat.twoStepInduction with
  | zero => exact fun hA hs hF j => n.pair_nonneg hμ hA hs hF j
  | one => exact fun hA hs hF j => sub_nonneg.mpr (n.pair_antitone hμ hA hs hF j.le_succ)
  | more m ih _ =>
    intro A F hA hs hF j
    let t : Site → Site := fun x => n.v + x
    have hT : IsLocalL2 μ (t '' A) (F ∘ translate n.v) :=
      hF.pullback (θ := t) (hμ.stationary n.v)
    have ht : t '' A ⊆ {x | k ≤ n.ht x} := by
      rintro _ ⟨x,hx,rfl⟩
      change k ≤ n.ht (n.v + x)
      rw [map_add,n.ht_v]
      exact (hs hx : k ≤ n.ht x).trans (le_add_of_nonneg_left (by decide))
    have h := ih (hA.union (hA.image t)) (Set.union_subset hs ht)
      ((hF.mono Set.subset_union_left).sub (hT.mono Set.subset_union_right)) j
    rwa [← pair_diff_twice n hμ hF.memLp] at h

theorem pair_moments (hμ : IsReflectionPositiveState μ) (hA : A.Finite)
    (hs : A ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) :
    ∃ m : FiniteMeasure (Set.Icc (0:ℝ) 1), ∀ j : ℕ,
      (∫ s, (s:ℝ) ^ j ∂(m : Measure (Set.Icc (0:ℝ) 1))) = n.pair μ k F F j :=
  exists_hausdorff_moments _ fun m => pair_completely_monotone n hμ m hA hs hF

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
