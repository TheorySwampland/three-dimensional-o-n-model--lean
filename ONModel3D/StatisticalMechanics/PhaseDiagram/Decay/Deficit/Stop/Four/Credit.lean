module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Raised

/-! One positive price covering all costs of the marked scalar test. -/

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

/-- The scalar drift and residual are funded at the same price as the terminal exceptions. -/
def Credit (B : One.Column S ↥(slab s w R)) (P : One.Panel B.site m J Λ ι)
    (p δ b x ρ : ℝ) : Prop :=
  ∀ U : Mark R, ∃ a : Record K → ℝ, Joint.One S.chance.tree p δ b ρ U a ∧
    (∀ ξ, x^2 * U.size^(2*δ) ≤ a ξ^2) ∧ B.LowCost P (U.label s w) a

theorem credit (hf : One.Fund B m J ℓ Λ p δ b C c z x)
    (hx : 0 ≤ x) (h : One.Charged B m J Λ p δ b D B.full)
    (hρ : D + 2*(x+z) + x ≤ ρ) : Credit B P p δ b x ρ := by
  have hp := hf.rows.moment
  have hp' := zero_lt_one.trans_le hp
  have hb := hf.rows.bound
  intro U
  have hi := U.size_pos
  obtain ⟨a,ha,hd⟩ := h U
  let y (ξ : Record K) := Schatten.norm 4 (Lift.pulse B.site m J Λ (U.label s w) (B.low ξ))
  have hy : Joint.One S.chance.tree p δ b (2*(x+z)) U y := hf.low U
  have h₁ : Joint.One S.chance.tree p δ b x U (fun _ => x * U.size^δ) :=
    Joint.One.of_const hp' hb hx hf.rows.layout.positive.le (fun _ => by positivity) fun _ => le_rfl
  let q (ξ : Record K) := a ξ + y ξ + x*U.size^δ
  have hq : Joint.One S.chance.tree p δ b ρ U q :=
    ((ha.add hp hy).add hp h₁).mono (zero_le_one.trans hb) hρ
  have h₂ (ξ) : a ξ ≤ q ξ := (le_add_of_nonneg_right (hy.nonneg ξ)).trans
    (le_add_of_nonneg_right (h₁.nonneg ξ))
  refine ⟨q,hq,fun ξ => ?_,B.priced P (hd.congr (fun _ _ _ => rfl) h₂) (fun ξ => ?_)⟩
  · have ht : (2:ℝ)*δ = δ * (2:ℕ) := by push_cast; ring
    rw [ht,Real.rpow_mul hi.le,Real.rpow_natCast]
    exact (le_of_eq (mul_pow x (U.size^δ) 2).symm).trans
      (pow_le_pow_left₀ (h₁.nonneg ξ) (le_add_of_nonneg_left
        (add_nonneg (ha.nonneg ξ) (hy.nonneg ξ))) 2)
  · rw [← B.low_sq]
    exact pow_le_pow_left₀ (hy.nonneg ξ) ((le_add_of_nonneg_left
      (ha.nonneg ξ)).trans (le_add_of_nonneg_right (h₁.nonneg ξ))) 2

theorem Bound.credit (h : Bound B m J Λ p δ b u)
    (hg : ∀ k ξ, B.γ k ξ ^ 2 ≤ 1/m)
    (he : ∀ U : Mark R, B.Exceptional P (fun _ => u * width δ U))
    (hl : 2*(x+z) ≤ u) (hf : One.Fund B m J ℓ Λ p δ b C c z x)
    (hD : One.Principal A C D) (hΛ : Λ.A = A) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (hρ : D * Lift.price Λ * (c*(6*u+z) + c^2) + 3*x + 2*(x+z) ≤ ρ) :
    Credit B P p δ b x ρ :=
  Four.credit hf hx (h.full hg he hl hf hD hΛ hz) (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
