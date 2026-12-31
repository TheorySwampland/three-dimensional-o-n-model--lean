module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the cost of stopping only once per chain. Factoring out
the prescribed decay per mark leaves a contraction of at most one
half along the unique continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

variable {α Ω : Type*} [MeasurableSpace Ω] {L : Layout α Ω}
    {μ : Measure Ω} {U : Set α} {X : Ω → ℝ} {B C ρ : ℝ} {n : ℕ}

/-- B pays for all children. A cut or a single-ball estimate
retains the decay of every previously enclosed mark. -/
inductive Run (L : Layout α Ω) (μ : Measure Ω) (B C ρ : ℝ) :
    ℕ → Set α → (Ω → ℝ) → Prop
  | children {V Y} : Bound L μ V Y B → Run L μ B C ρ 0 V Y
  | mark {n U V X Y a d} (inner : Run L μ B C ρ n V Y) (step : Step L μ U V X Y a d)
      (stop : a ≤ C*ρ^n*B) (first : n = 0 → d ≤ 1) (gap : 0 < n → d ≤ ρ/2) :
      Run L μ B C ρ (n+1) U X

def fee (C ρ : ℝ) := 2*(C+1)/ρ

theorem fee_one (hC : 0 ≤ C) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) : 1 ≤ fee C ρ := by
  rw [fee,le_div_iff₀ hρ,one_mul]
  linarith only [hC,hρ']

theorem Run.bound (h : Run L μ B C ρ n U X) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Bound L μ U X (fee C ρ * ρ^n * B) := by
  have he : fee C ρ * ρ = 2*(C+1) := div_mul_cancel₀ _ hρ.ne'
  induction h with
  | children h =>
    rw [pow_zero,mul_one]
    exact h.mono (le_mul_of_one_le_left hB (fee_one hC hρ hρ'))
  | @mark n U V X Y a d inner hstep stop first gap ih =>
    rw [pow_succ',← mul_assoc,he]
    cases n with
    | zero =>
      cases inner with
      | children h =>
        refine (hstep.bound h).mono ?_
        rw [pow_zero,mul_one] at stop ⊢
        have hd := mul_le_mul_of_nonneg_right (first rfl) hB
        linarith only [stop,hd,hB,mul_nonneg hC hB]
    | succ n =>
      refine (hstep.bound ih).mono ?_
      have h₀ : 0 ≤ ρ^(n+1)*B := by positivity
      have hf : 0 ≤ fee C ρ := zero_le_one.trans (fee_one hC hρ hρ')
      have hd := mul_le_mul_of_nonneg_right (gap (Nat.succ_pos n))
        (show 0 ≤ fee C ρ * ρ^(n+1)*B by positivity)
      have hs : ρ/2 * (fee C ρ * ρ^(n+1)*B) = (C+1)*ρ^(n+1)*B := by
        rw [show ρ/2 * (fee C ρ * ρ^(n+1)*B) = (fee C ρ * ρ)/2 * ρ^(n+1)*B by ring,he]
        ring
      linarith only [stop,hd,hs,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
