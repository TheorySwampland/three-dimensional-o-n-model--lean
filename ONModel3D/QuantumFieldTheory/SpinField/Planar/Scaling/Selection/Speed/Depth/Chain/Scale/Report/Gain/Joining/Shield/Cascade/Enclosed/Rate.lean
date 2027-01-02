module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the exponent before any damping constant. Every sufficiently large dyadic gap then pays both the initial product cost and the mirror error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Filter Real
open Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
  (scaled_cost exponential half_exp)
open scoped Topology

variable {D B C K : ℝ} {p : ℕ}

theorem enclosed_rate (hp : D < (p:ℝ)) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, η ≤ exp (-((2:ℝ)^n)/2) →
      ∀ δ : ℝ, δ ≤ K * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n) →
      B * (((2:ℝ)^n)^(-(p:ℝ)) + 2*δ) * C ≤ ((2:ℝ)^n)^(-D) := by
  have ht : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [ht.eventually (scaled_cost hp (2*B*C*(1+2*K)) 1),
    ht.eventually (exponential one_pos (by norm_num : (0:ℝ) < 1/4) (4*B*C*K) D)]
    with n h₁ h₂ η hη δ hδ
  have h₃ : Real.sqrt η ≤ exp (-((1/4:ℝ)*((2:ℝ)^n)^(1:ℝ))) := by
    refine (Real.sqrt_le_sqrt hη).trans_eq ?_
    rw [neg_div,half_exp,Real.rpow_one]
    congr 1
    ring
  have h₄ := (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*B*C*K)).trans h₂
  have h₅ : ((2:ℝ)⁻¹ ^ p)^n = (1/((2:ℝ)^n))^p := by
    rw [← pow_mul,Nat.mul_comm p n,pow_mul,inv_pow,one_div]
  rw [h₅] at hδ
  rw [show ((2:ℝ)^n)^(-(p:ℝ)) = (1/((2:ℝ)^n))^p by
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,one_div,inv_pow]]
  linarith only [h₁,h₄,mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ B*C)]

theorem enclosed_choice (hD : 0 < D) :
    ∃ p : ℕ, 0 < p ∧ D < p ∧ ∀ B C K : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ K →
      ∀ᶠ n : ℕ in atTop, ∀ η : ℝ, η ≤ exp (-((2:ℝ)^n)/2) →
        B * (((2:ℝ)^n)^(-(p:ℝ)) + 2*(K * (Real.sqrt η + ((2:ℝ)⁻¹ ^ p)^n))) * C
          ≤ ((2:ℝ)^n)^(-D) := by
  obtain ⟨p,hp⟩ := exists_nat_gt D
  refine ⟨p,Nat.cast_pos.mp (hD.trans hp),hp,?_⟩
  intro B C K hB hC hK
  filter_upwards [enclosed_rate hp hB hC hK] with n hn η hη
  exact hn η hη _ le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
