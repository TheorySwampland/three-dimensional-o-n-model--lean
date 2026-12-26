module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Label

/-! The provisional scalar square function supplies the input to every linear drift insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open Joint.Control (sheet width width_pos)
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w p δ b u : ℝ}
  {Λ : Scale ↥(slab s w R)} {B : One.Column S ↥(slab s w R)} {ξ : Record K}

variable {A C D c z x ρ : ℝ} {ℓ : ℕ} {ι : Type} [Fintype ι] {P : One.Panel B.site m J Λ ι}

omit [Fintype ι] in
theorem Bound.observed (h : Bound B m J Λ p δ b u)
    (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m)
    (he : ∀ U : Mark R, B.Exceptional P (fun _ => u * width δ U))
    (hl : 2*(x+z) ≤ u) (hf : One.Fund B m J ℓ Λ p δ b C c z x) :
    One.Stack B m J Λ p δ b (3*u) B.observed := by
  intro U
  have h₁ := (promoted hf.low U).mono (zero_le_one.trans hf.rows.bound) hl
  have h₂ (ξ : Record K) : B.lowPart (weight B.site m J Λ U) ξ ≤ (u * width δ U)^2 := by
    rw [← B.low_sq]
    exact pow_le_pow_left₀ (h₁.nonneg ξ) (h₁.weak ξ) 2
  have h₃ := h.pulse_bound hg U (he U) h₂
  refine h₃.le h.moment.le (fun _ => Schatten.norm_nonneg _ _) fun ξ => ?_
  rw [trim_pulse h.constant,B.observed_norm]

omit [Fintype ι] in
theorem Bound.raised (h : Bound B m J Λ p δ b u)
    (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m)
    (he : ∀ U : Mark R, B.Exceptional P (fun _ => u * width δ U))
    (hl : 2*(x+z) ≤ u) (hf : One.Fund B m J ℓ Λ p δ b C c z x) :
    One.Stack B m J Λ p δ b (6*u+z) B.raised := by
  rw [B.raised_eq,show 6*u = 2*(3*u) by ring]
  exact ((h.observed hg he hl hf).bound h.moment zero_le_two (raw_le B)).add hf.cubic hf.rows.moment

omit [Fintype ι] in
theorem Bound.full (h : Bound B m J Λ p δ b u)
    (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m)
    (he : ∀ U : Mark R, B.Exceptional P (fun _ => u * width δ U))
    (hl : 2*(x+z) ≤ u) (hf : One.Fund B m J ℓ Λ p δ b C c z x)
    (hD : One.Principal A C D) (hΛ : Λ.A = A) (hz : 0 ≤ z) :
    One.Charged B m J Λ p δ b (D * Lift.price Λ * (c*(6*u+z) + c^2) + x + x) B.full := by
  have hu := h.positive
  exact (hD.marked hΛ hf.rows hf.prior (by positivity) (h.raised hg he hl hf)).full
    hf.pure hf.mixed hf.rows.moment

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
