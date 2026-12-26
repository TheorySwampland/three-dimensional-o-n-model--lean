module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Comparison
import Mathlib.Tactic

/-! The deficit at any nonnegative bounded observation is eventually
bounded below by an arbitrarily small negative error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

variable {f : Y →ᵇ ℝ} {A : ℝ}

theorem Read.upper (r : Read μ X u v ν a b q) (r' : Read μ X u' v' ν a' b' q)
    (h : Density ν a b K) (h' : Density ν a' b' K)
    (hX : ∀ᶠ n in atTop, Measurable (X n)) (hf : ∀ y, 0 ≤ f y)
    (hp : 0 < A) (hA : ∀ y, f y ≤ A) (he : 0 < ε) :
    ∀ᶠ n in atTop, weight (μ n) (X n) (v n) (v' n) f ≤ weight ν id b b' f + ε := by
  let τ := ε / 2 / A
  have ht : 0 < τ := by unfold τ; positivity
  have hτ : τ * A = ε/2 := div_mul_cancel₀ _ hp.ne'
  have h₁ := h.model_integral h' ht hf hA
  have h₂ := h'.model_integral h ht hf hA
  rw [weight_comm ν id b' b] at h₂
  have hlim := (r.square (f * h.ratio h' ht)).add (r'.square (f * h'.ratio h ht))
  have hu := (add_le_add h₁ h₂).trans_lt
    (show _ < 2 * (weight ν id b b' f + ε) from by linarith only [he, hτ])
  filter_upwards [hX, r.eventually, r'.eventually, hlim.eventually (gt_mem_nhds hu)]
    with n hx hv hv' hn
  exact le_of_mul_le_mul_left ((h.pair_integral h' ht hf hx hv.2.1 hv'.2.1).trans hn.le) zero_lt_two

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
