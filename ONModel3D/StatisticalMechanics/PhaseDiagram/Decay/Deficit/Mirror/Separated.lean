module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Between

/-! The separated estimate for several signed insertions and intervening ordinary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift
open Source (Within Steep Cancels moved gain)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {a b c d : ℤ} {F G : SpinConfiguration N → ℝ} {A B : ℝ}

variable {ι κ : Type*} {s : Finset ι} {t : Finset κ}
  {u v : ι → ℤ} {p q : κ → ℤ} {X : ι → SpinConfiguration N → ℝ}
  {Y : κ → SpinConfiguration N → ℝ} {C : ι → ℝ} {D : κ → ℝ}

theorem integral_between (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : ∀ i ∈ s, SlabBound ν n (u i) (v i) (X i) (C i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≤ u j ∨ v j ≤ u i)
    (hY : ∀ j ∈ t, Within n (p j) (q j) (Y j))
    (hD : ∀ j ∈ t, ∀ σ, |Y j σ| ≤ D j)
    (hp : ∀ i ∈ s, ∀ j ∈ t, q j ≤ u i ∨ v i ≤ p j) :
    |∫ σ, (∏ i ∈ s, X i σ) * ∏ j ∈ t, Y j σ ∂ν.toMeasure| ≤
      (∏ i ∈ s, C i) * ∏ j ∈ t, D j := by
  let r := s.image u ∪ t.image p
  let w := s.image v ∪ t.image q
  obtain ⟨a, ha⟩ := r.finite_toSet.bddBelow
  obtain ⟨b, hb⟩ := w.finite_toSet.bddAbove
  have h₁ : ∀ i ∈ s, a ≤ u i ∧ v i ≤ max a b :=
    fun i hi => ⟨ha (mem_union_left _ (mem_image_of_mem _ hi)),
      (hb (mem_union_left _ (mem_image_of_mem _ hi))).trans (le_max_right _ _)⟩
  have h₂ : ∀ j ∈ t, a ≤ p j ∧ q j ≤ max a b :=
    fun j hj => ⟨ha (mem_union_right _ (mem_image_of_mem _ hj)),
      (hb (mem_union_right _ (mem_image_of_mem _ hj))).trans (le_max_right _ _)⟩
  simpa only [Pi.mul_apply, Finset.prod_apply] using
    (SlabBound.between hr (le_max_left a b) hX h₁ hd hY hD h₂ hp).integral_le hr

/-- The gains of all the shifted insertions multiply. There is no separation assumption on
different ordinary readings. -/
theorem separated_slabs {r k g : ι → ℕ} {m : ι → ℝ} {γ : ι → Site → ℝ}
    (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n)
    (hu : ∀ i ∈ s, u i ≤ v i) (hX : ∀ i ∈ s, Within n (u i) (v i) (X i))
    (hC : ∀ i ∈ s, ∀ σ, |X i σ| ≤ C i)
    (hγ : ∀ i ∈ s, Cancels (r i) (k i) (m i) (γ i))
    (hk : ∀ i ∈ s, 0 < k i) (hg : ∀ i ∈ s, gain * r i ≤ g i) (hg' : ∀ i ∈ s, 0 < g i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i + g i ≤ u j - g j ∨ v j + g j ≤ u i - g i)
    (hY : ∀ j ∈ t, Within n (p j) (q j) (Y j))
    (hD : ∀ j ∈ t, ∀ σ, |Y j σ| ≤ D j)
    (hp : ∀ i ∈ s, ∀ j ∈ t, q j ≤ u i - g i ∨ v i + g i ≤ p j) :
    |∫ σ, (∏ i ∈ s, moved (r i) (γ i) (X i) σ) * ∏ j ∈ t, Y j σ ∂ν.toMeasure| ≤
      (∏ i ∈ s, m i * (gain * r i / g i) ^ k i * C i) * ∏ j ∈ t, D j :=
  integral_between (u := fun i => u i - g i) (v := fun i => v i + g i) hr
    (fun i hi => .of_moved hr hn (hu i hi) (hX i hi) (hC i hi) (hγ i hi) (hk i hi) (hg i hi)
      (hg' i hi)) hd hY hD hp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
