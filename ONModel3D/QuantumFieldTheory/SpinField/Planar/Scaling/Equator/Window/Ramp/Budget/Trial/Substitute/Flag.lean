module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Remove
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Output
import Mathlib.Tactic.Linarith

/-! A per-history comparison valid before restricting the wall input.
The terms that depend on the mass of the good branch are explicit, so
they can be averaged under the true experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set

namespace Prior

variable {Z X : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasure ρ] {G : Set Z} (p q : Prior ρ)

/-- Contribution of the original log density ratio on the excluded inputs. -/
def excluded (G : Set Z) :=
  ∫ z in Gᶜ, p.d z * (Real.log (p.d z) - Real.log (q.d z)) ∂ρ

/-- On averaging the first prior over the terminal this becomes minus
the good probability times its logarithm. -/
def flag (G : Set Z) := p.share G * (-Real.log (q.share G))

theorem restricted (G : Set Z) :
    divergence (ρ.restrict Gᶜ) p.d q.d = p.excluded q G - p.share Gᶜ + q.share Gᶜ := by
  have hi : Integrable (fun z => p.d z * (Real.log (p.d z) - Real.log (q.d z)))
      (ρ.restrict Gᶜ) := (p.cont.mul ((p.cont.log fun z => (p.pos z).ne').sub
        (q.cont.log fun z => (q.pos z).ne'))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun z => p.d z * (Real.log (p.d z) - Real.log (q.d z)) - p.d z)
      (ρ.restrict Gᶜ) := hi.sub p.integrable.restrict
  unfold divergence delta excluded share
  rw [integral_add hj q.integrable.restrict, integral_sub hi p.integrable.restrict]

private theorem flag_bound (hG : MeasurableSet G) :
    delta (p.share G) (q.share G) + divergence (ρ.restrict Gᶜ) p.d q.d ≤
      p.excluded q G + p.flag q G := by
  have hs := p.share_mem G
  have hh := mul_nonpos_of_nonneg_of_nonpos hs.1 (Real.log_nonpos hs.1 hs.2)
  rw [p.restricted q]
  unfold flag delta
  linarith only [hh, p.share_add hG, q.share_add hG]

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [SecondCountableTopology Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : Z → X → ℝ}
    {m : Z → Fin 2 → ℝ} {a : ℝ}

/-- Comparison in the presence of exceptional wall inputs, for each
pair of priors separately. No capacity bound is imposed on the inner
report. The only unbounded error uses the original input density ratio. -/
theorem unflag (hk : Continuous k.uncurry) (hpos : ∀ z x, 0 < k z x)
    (h₁ : ∀ z, (∫ x, k z x ∂μ) = 1)
    (hm : ∀ i, Continuous fun z => m z i) (hu : ∀ z i, |m z i| ≤ 1 / 4)
    (ha : 0 ≤ a) (hb : a ≤ 1) (hG : MeasurableSet G)
    (h : ∀ h : ρ G ≠ 0, divergence μ ((p.given h).out k) ((q.given h).out k) ≤
      (1 - a) * bitCost ((p.given h).mean m) ((q.given h).mean m) +
        a * divergence (ρ.restrict G) (p.given h).d (q.given h).d) :
    divergence μ (p.out k) (q.out k) ≤
      (1 - a) * bitCost (p.mean m) (q.mean m) + a * divergence ρ p.d q.d +
        2 * (p.share Gᶜ + q.share Gᶜ) + p.excluded q G + p.flag q G := by
  have hsum := add_nonneg (p.share_mem Gᶜ).1 (q.share_mem Gᶜ).1
  by_cases h₀ : ρ G = 0
  · have hz : p.share G = 0 := by simp [share, h₀]
    have hw : q.share G = 0 := by simp [share, h₀]
    have ht := p.flag_bound q hG
    rw [hz, hw] at ht
    have hn := divergence_nonneg (ρ := ρ) p.pos q.pos
    have hcost := bitCost_nonneg (p.mean_bound hm hu) (q.mean_bound hm hu)
    have hzero : divergence (ρ.restrict G) p.d q.d = 0 := by simp [divergence, h₀]
    have he : delta (0 : ℝ) 0 = 0 := by simp [delta]
    linarith only [ht, hsum, he, hzero, p.through q hk hpos h₁, p.split q hG,
      mul_nonneg (sub_nonneg.mpr hb) hcost, mul_nonneg ha hn]
  have hs := p.separate q hk hpos h₁ hG h₀
  have hx := mul_le_mul_of_nonneg_left (h h₀) (p.share_pos h₀).le
  have hy := mul_le_mul_of_nonneg_left (p.trial_cost q hm hu hG h₀) (sub_nonneg.mpr hb)
  have hj := mul_le_mul_of_nonneg_left (p.drop_branch q h₀) ha
  have ht := mul_le_mul_of_nonneg_left (p.split q hG).ge ha
  linarith only [hs, hx, hy, hj, ht, p.flag_bound q hG, mul_nonneg ha hsum,
    mul_nonneg ha (divergence_nonneg (ρ := ρ.restrict Gᶜ) p.pos q.pos)]

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
