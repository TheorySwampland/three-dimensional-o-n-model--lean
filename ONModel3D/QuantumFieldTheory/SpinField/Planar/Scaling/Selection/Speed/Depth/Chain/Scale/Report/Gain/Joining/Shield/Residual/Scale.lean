module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Schedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Choose one radius for the terminal activity and every later layer. The amplification is fixed before the parameter tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open Finset hiding expect
open scoped Classical
open Network Network.Flow
open Real (exp)
open Filter
open Activation.Record (ceiling)
open Translation.Packet (capacity)
open Translation.Reversal (tariff)
variable {θ : Wide} {a y χ b R H L κ t : ℝ} {m n d : ℕ}

open scoped Topology

def gross (θ : Wide) (a χ b t : ℝ) (n : ℕ) :=
  4*8*a^χ * exp θ.val * exp (2*b*|t| * n)

theorem gross_nonneg (ha : 0 ≤ a) : 0 ≤ gross θ a χ b t n := by
  unfold gross
  positivity

theorem gross_le (ha : 0 ≤ a) (hr : 0 ≤ R) (hb : 2*b*|t| ≤ R) :
    gross θ a χ b t n ≤ 9*(Initial.cap (ceiling θ) R n * a^χ) := by
  have he : 2*b*|t| * n ≤ R*((n:ℝ)+1) :=
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr)
  rw [gross,Initial.cap,ceiling]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans ?_
  calc
    _ = 4*(8*exp θ.val * exp (R*((n:ℝ)+1)) * a^χ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem real_budget (m : ℕ) (H L κ b : ℝ) (hr : 0 < R) :
    ∀ᶠ t : ℝ in 𝓝 0, 2*b*|t| ≤ R ∧
      2*capacity H*(tariff m H L κ*‖(t:ℂ)‖) ≤ R := by
  have h₀ := (tendsto_id (α := ℝ) (x := 𝓝 0)).abs
  have h₁ := h₀.const_mul (2*b)
  have h₂ := (h₀.const_mul (tariff m H L κ)).const_mul (2*(capacity H:ℝ))
  simp only [id_eq,abs_zero,mul_zero] at h₁ h₂
  simpa only [Complex.norm_real,Real.norm_eq_abs] using
    (h₁.eventually_le_const hr).and (h₂.eventually_le_const hr)

theorem large_terminal {c : ℝ} (hc : 0 < c) (y : ℝ) :
    ∀ᶠ N : ℕ in atTop, y ≤ exp (c*N) :=
  (Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).eventually (eventually_ge_atTop _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
