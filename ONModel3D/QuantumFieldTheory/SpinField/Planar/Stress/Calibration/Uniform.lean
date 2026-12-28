module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Tail

/-!
# Uniform prediction bounds for subtracting a fixed template

At the initial radius the price of the trial subtraction involves the
antipodal reading at that same radius. This form works also for a family
of probes whose support grows.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
    {ε C H θ e M L : ℝ} {V X : Observable} {r t n k : ℕ}

namespace Reference

variable {s t₀ : ℕ}

local notation "w" => antipodal ν Δ c V

/-- Choose the scale ratio before the support and the observable. -/
theorem trials (h : Reference ν Δ c ε H V s t₀)
    (htol : Tolerance ε C H θ e) (hf : FiniteComparison ν Δ c ε C)
    {d : ℝ} (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℕ, s ≤ r → ∀ t, K * r ≤ t →
      ∀ X, Admissible c X → DependsOn X (box r : Set Site) →
        ∃ u, u / θ ≤ d ∧ Trial ν Δ c ε C H θ u V X r t := by
  let u := min e (d * θ)
  have hu : 0 < u := lt_min htol.error (mul_pos hd htol.pos)
  obtain ⟨K, hK, hstep⟩ := hf u hu
  refine ⟨max K t₀, hK.trans_le (le_max_left _ _), fun r hr t ht X hX hsup =>
    ⟨u, (div_le_iff₀ htol.pos).2 (min_le_right _ _),
      htol.shrink hu (min_le_left _ _), ?_, ?_, hX, hsup⟩⟩
  · exact (hstep r (h.radius.trans_le hr)).later
      ((Nat.mul_le_mul_right r (le_max_left _ _)).trans ht)
  · have h₁ := (Nat.le_mul_of_pos_right (max K t₀) (h.radius.trans_le hr)).trans ht
    have h₂ := (Nat.le_mul_of_pos_left r (hK.trans_le (le_max_left K t₀))).trans ht
    exact h.restrict hr ((le_max_right _ _).trans h₁) h₂

/-- Every fixed admissible observable admits the required power saving. -/
theorem powerSaving (h : Reference ν Δ c ε H V s t₀)
    (htol : Tolerance ε C H θ e) (hf : FiniteComparison ν Δ c ε C)
    (hX : Admissible c X) : PowerSaving ν Δ c V w (ε / 2) X (leading ν Δ c w X) := by
  obtain ⟨K, _, hK⟩ := h.trials htol hf one_pos
  obtain ⟨r, hr⟩ := hX.2.2.1
  obtain ⟨_, _, hi⟩ := hK (max s r) (le_max_left _ _) _ le_rfl X hX
    (dependsOn_box_mono (le_max_right _ _) hr)
  exact hi.powerSaving hf

/-- The initial cost is uniform even before a separate bound on the meter is known. -/
theorem uniform (h : Reference ν Δ c ε H V s t₀)
    (htol : Tolerance ε C H θ e) (hf : FiniteComparison ν Δ c ε C)
    {d : ℝ} (hd : 0 < d) :
    ∃ K : ℕ, 0 < K ∧ ∀ r : ℕ, s ≤ r → ∀ t, K * r ≤ t →
      ∀ X, Admissible c X → DependsOn X (box r : Set Site) →
        ∀ M, PredictionBound ε r t X M →
          let A := M + 2 * H * |antipodal ν Δ c X t|
          let u := leading ν Δ c w X
          |u * w t - antipodal ν Δ c X t| ≤ d * A ∧
          ∀ n, t ≤ n → PredictionBound ε r n (X - u • V)
            (4 * 2 ^ (ε / 2) * ((t : ℝ) / n) ^ (ε / 2) * A) := by
  obtain ⟨K, hp, hK⟩ := h.trials htol hf hd
  refine ⟨K, hp, fun r hr t ht X hX hsup M hM => ?_⟩
  obtain ⟨u, hu, hi⟩ := hK r hr t ht X hX hsup
  have hu₀ := hi.initial le_rfl hM
  refine ⟨(hi.measured hf le_rfl hu₀).trans (mul_le_mul_of_nonneg_right hu hu₀.nonneg),
    fun n hn => ?_⟩
  refine (hi.limiting hf hn (hi.decay hu₀ hn)).mono ?_
  ring_nf
  exact le_rfl

end Reference
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
