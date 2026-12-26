module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Moment

/-! Improving all the interior scalar tests with one common factor. -/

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

theorem Credit.better (hc : Credit B P p δ b x ρ)
    {e ε τ : ℝ} (hm : Moment p e D) (hp : 0 < p) (hu : 0 < u) (hb : 1 ≤ b)
    (hr : 0 ≤ ρ) (he : D*ρ ≤ ε*u) (hτ : One.Column.strength Λ.v τ ≤ e)
    (hs : ∀ U : Mark R, ∀ ξ, ‖B.path (weight B.site m J Λ U) 0 ξ‖ ≤ ρ * U.size^δ)
    (h : ∀ U : Mark R, ∀ a : Record K → ℝ, (∀ ξ, x^2 * U.size^(2*δ) ≤ a ξ^2) →
      B.LowCost P (U.label s w) a → B.Meter P (U.label s w) τ (fun ξ => 10*a ξ)) :
    (tests B m J Λ hp δ hu).Better S.chance.tree b ε := by
  intro U
  obtain ⟨a,ha,hx,hl⟩ := hc (promote U)
  have h₁ := h (promote U) a hx hl
  rw [promote_label] at h₁
  have h₂ := ha.strong
  rw [promote_size] at h₂
  have hi := U.size_pos
  have h₃ (ξ : Record K) : ‖B.path (weight B.site m J Λ U) 0 ξ‖ ≤ ρ*b*U.size^δ :=
    (hs U ξ).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr hb) (by positivity))
  rw [scale]
  refine (hm.pay h₁ hτ (by positivity) h₃ h₂).trans ?_
  change D * (ρ*b*U.size^δ) ≤ ε*b^(1:ℕ) * (u * U.size^δ)
  rw [pow_one]
  exact le_trans (le_of_eq (by ring : D * (ρ*b*U.size^δ) = D*ρ*(b*U.size^δ)))
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ b*U.size^δ)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
