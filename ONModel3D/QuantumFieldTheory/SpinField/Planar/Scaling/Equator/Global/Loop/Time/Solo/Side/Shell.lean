module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Sector.ShellSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! First smooth the column bound with the actual shifted arms.
The common logarithmic window transfers both terms. Its width
cancels exactly in the cost of the far angular signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion UniqueCFT.Selection.Loop
open Probe.Straight.Side.Sector Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M α β b t K : ℝ}

def localCost (α K : ℝ) := exp (α * log 2) / log 2 * K * factor α
def farCost (α : ℝ) := 16 * exp (α * log 2)^2

theorem localCost_nonneg (α : ℝ) (hK : 0 ≤ K) : 0 ≤ localCost α K := by
  unfold localCost
  have hf := factor_pos α
  have hl := log_pos one_lt_two
  positivity

private theorem window {V : ℝ → ℝ} (ha : 0 < α) (hw : Weighted α V t)
    (hm : Measurable V) (hp : ∀ s, 0 ≤ V s) :
    Weighted α (fun x => ∫ z in Icc x (x+log 2), V z) t ∧
    smooth α (fun x => ∫ z in Icc x (x+log 2), V z) t ≤
      log 2 * (exp (α*log 2) * smooth α V t) := by
  have h := (log_pos one_lt_two).le
  have he : (fun x => ∫ z in Icc x (x+log 2), V z) =
      (fun x => ∫ z in (0:ℝ)..log 2, V (x+z)) := by
    funext x
    rw [intervalIntegral.integral_comp_add_left,add_zero,
      intervalIntegral.integral_of_le (le_add_of_nonneg_right h),integral_Icc_eq_integral_Ioc]
  rw [he]
  simpa only [sub_zero] using hw.window ha hm hp h (neg_nonpos.mpr h) le_rfl

theorem shell (hs : StripEntropy S M) (ha : 0 < α) (ha' : α < 1/64)
    (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (hb : b ∈ Ioc 0 (β/4))
    (hv : Weighted α (Tube.arm S 1) t) (hf : Weighted α (farLog S (1/128) β) t)
    (hK : 0 ≤ K)
    (hc : ∀ x, (∫ z in Icc x (x+log 2), shellLog S (armLength 8) β b z) ≤
        K*reading (Tube.arm S 1) b x*b^(1/8:ℝ) +
          (2*b*(8/β))*(∫ z in Icc x (x+log 2), farLog S (1/128) β z)) :
    Weighted α (shellLog S (armLength 8) β b) t ∧
    smooth α (shellLog S (armLength 8) β b) t ≤
      b^(1/8:ℝ) * (localCost α K * (1 + smooth α (Tube.arm S 1) t)) +
        b * (farCost α / β * smooth α (farLog S (1/128) β) t) := by
  have hp := hb.1
  have hq := hβ.1
  have hl := log_pos one_lt_two
  have hx := shifted_reading ha ha' (show b ∈ Ioc 0 1 from
    ⟨hp,by linarith only [hb.2,hβ.2]⟩) hv (arm_measurable hs) (arm_nonneg hs)
  have hy := window ha hf (far_measurable hs _ _) (farLog_nonneg hs _ hq)
  have hg := price_add (price_scale (by positivity : 0 ≤ b^(1/8:ℝ)) (price_scale hK hx))
    (price_scale (by positivity : 0 ≤ 2*b*(8/β)) hy)
  have ht := transfer ha (shell_log_measurable hs β b) (shellLog_nonneg _ _ _ hp)
    (fun x => shell_integrable_time hs hβ hb x _) hg.1 (fun x => by
      rw [mul_comm (b^(1/8:ℝ))]
      exact hc x)
  refine ⟨ht.1,ht.2.trans ((mul_le_mul_of_nonneg_left hg.2
    (by positivity : 0 ≤ exp (α*log 2)/log 2)).trans_eq ?_)⟩
  unfold localCost farCost
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo.Side
end
