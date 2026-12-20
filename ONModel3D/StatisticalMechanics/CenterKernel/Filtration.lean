module

public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison
public import ONModel3D.StatisticalMechanics.CenterKernel.Event
public import Mathlib.Probability.Process.Filtration

/-! Increasing inner windows and their posterior martingale identities,
center-kernel/rigid.md, lines 85–90 and center-kernel/latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison

open MeasureTheory

variable {N : ℕ+} (c : Comparison N)

def filtration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (SpinConfiguration N)) where
  seq j := MeasurableSpace.comap (read (c.inner j)) inferInstance
  mono' := by
    intro i j hij
    let R : Pattern N (c.inner j) → Pattern N (c.inner i) :=
      Finset.restrict₂ (π := fun _ => Spin N) (c.inner_mono hij)
    have hR : Continuous R := Finset.continuous_restrict₂ _
    exact MeasurableSpace.comap_le_comap_of_eq_comp R hR.measurable rfl
  le' j := (continuous_read (c.inner j)).measurable.comap_le

theorem adapted_posterior (hβ : 0 ≤ c.β) {j : ℕ} (hj : 1 ≤ j) (hl : j+1 ≤ c.L) :
    StronglyMeasurable[c.filtration j] (c.posterior j) := by
  have hr := c.valid hβ hj hl
  have he : c.posterior j = (c.posterior j ∘ fillRegion (c.inner j) c.ω) ∘ read (c.inner j) := by
    funext σ
    exact hr.depends fun x hx => by simp [fillRegion, read, show x ∈ c.inner j from hx]
  apply Measurable.stronglyMeasurable
  exact Measurable.of_comap_le (MeasurableSpace.comap_le_comap_of_eq_comp _
    (hr.continuous.comp (continuous_fill _ c.ω)).measurable he)

private theorem posterior_event {j : ℕ}
    (hr : Posterior (c.inner j) c.left c.right (c.posterior j))
    {s : Set (SpinConfiguration N)} (hs : MeasurableSet[c.filtration j] s) :
    c.left.toMeasure.real s - c.right.toMeasure.real s =
      ∫ σ in s, c.posterior j σ ∂mass c.left c.right := by
  obtain ⟨E, he, rfl⟩ := hs
  simpa only [map_measureReal_apply (continuous_read _).measurable he] using hr.event E he

theorem integral_posterior (hβ : 0 ≤ c.β) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j)
    (hl : j+1 ≤ c.L) {s : Set (SpinConfiguration N)} (hs : MeasurableSet[c.filtration i] s) :
    (∫ σ in s, c.posterior i σ ∂mass c.left c.right) =
      ∫ σ in s, c.posterior j σ ∂mass c.left c.right :=
  (c.posterior_event (c.valid hβ hi (by omega)) hs).symm.trans
    (c.posterior_event (c.valid hβ (hi.trans hij) hl) (c.filtration.mono hij s hs))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel.Comparison
end
end
