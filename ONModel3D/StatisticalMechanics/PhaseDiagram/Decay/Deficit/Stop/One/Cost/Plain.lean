module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Fund

/-! Payment of the bounded observable in terms of its own scalar square function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {B : Column S ↥(slab s w R)}

open Joint (LowSplit)
open Joint.LowSplit (power rate fractionPower)
variable {d : ℕ} {A D E a c z η : ℝ}

variable {x y τ : ℝ}

variable {α ε : ℝ} {ι : Type} [Fintype ι]

theorem plain_price {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hx : 0 ≤ x) (h : r * (2*c + c*z + c^2) + 2*x ≤ α) :
    r * (c * (2*t + z) + c^2) + x + x ≤ α * (1+t) := by
  have h₁ : r * (2*c) ≤ α := by
    linarith [mul_nonneg hr (add_nonneg (mul_nonneg hc hz) (sq_nonneg c))]
  linarith [mul_le_mul_of_nonneg_right h₁ ht,mul_nonneg hr hc]

theorem Fund.plain (h : Fund B m J ℓ Λ p δ b C c z x)
    (hp : Principal A C D) (hΛ : Λ.A = A) (P : Panel B.site m J Λ ι)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hα : 2*(x+z) ≤ α)
    (hd : D * Lift.price Λ * (2*c + c*z + c^2) + 2*x ≤ α) (he : ε ≤ α^2) :
    ∃ a : Record K → ℝ, B.LowCost P none a ∧ (∀ ξ, ε ≤ a ξ^2) ∧
      ∀ ξ, a ξ ≤ α * (1 + B.pulse (weight B.site m J Λ none) ξ) := by
  let t := B.pulse (weight B.site m J Λ none)
  let a (ξ : Record K) := α * (1 + t ξ)
  have ht (ξ : Record K) : 0 ≤ t ξ := Real.sqrt_nonneg _
  have hα' : 0 ≤ α := by linarith
  have ha (ξ : Record K) : α ≤ a ξ :=
    le_mul_of_one_le_right hα' (le_add_of_nonneg_right (ht ξ))
  have h₁ := B.full_charge (hp.plain hΛ h.rows h.prior) h.pure.plain h.mixed.plain
  have h₂ : Charge B.site m J Λ none S.time B.full a := by
    refine h₁.congr (fun _ _ _ => rfl) fun ξ => ?_
    have hr := mul_pos hp.positive (Lift.price_pos Λ)
    refine le_trans ?_ (plain_price hr.le (ht ξ) h.rows.nonneg hz hx hd)
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (h.raised_plain ξ) h.rows.nonneg) le_rfl) hr.le) le_rfl) le_rfl
  exact ⟨a,B.priced P h₂ (fun ξ => (h.low_plain ξ).trans
    (pow_le_pow_left₀ (by positivity) (hα.trans (ha ξ)) 2)),
    fun ξ => he.trans (pow_le_pow_left₀ hα' (ha ξ) 2),fun _ => le_rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
