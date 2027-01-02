module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Difference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the same marked empty reading twice. No estimate of its common denominator is needed. -/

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

open Acceleration.Register (Geometry)
open Translation.Reversal (feeAt)
open Translation.Reversal.Direct (Bill)
open Physical.Stationary.Measured (Resolved)
open Activation.Record (Reading series vacuum panel)
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {A : Type} [MeasurableSpace A]
    {Z : Translation.Tilt A} {U : ℕ → Finset Site} {N₀ : ℕ} {M : Finset Site}
    {g f : Finset Site → ℂ} {c D r u δ x z : ℝ}

theorem gross_sharp (ha : 0 ≤ a) (hr : 0 ≤ R) (hb : 2*b*|t| ≤ R) :
    gross θ a χ b t n ≤ 4*(Initial.cap (ceiling θ) R n * a^χ) := by
  have he : 2*b*|t| * n ≤ R*((n:ℝ)+1) :=
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr)
  rw [gross,Initial.cap,Activation.Record.ceiling]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans_eq ?_
  ring

theorem fair_pair {s : ℝ} {g' f' : Finset Site → ℂ}
    (h : Bill m H U N₀ Z M t g f (feeAt L D) κ
      (tariff m H L κ*‖(t:ℂ)‖) (gross θ a χ b s n) y)
    (h' : Bill m H U N₀ Z M t g' f' (feeAt L D) κ
      (tariff m H L κ*‖(t:ℂ)‖) (gross θ a χ b s n) y)
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hm : M.card ≤ n)
    (hr : 0 ≤ R) (hs : y*R ≤ 1) (ha : 0 ≤ a)
    (hb : 2*b*|s| ≤ R) (hv : 2*capacity H*(tariff m H L κ*‖(t:ℂ)‖) ≤ R)
    (hx : x = (Translation.Reversal.evaluate (t:ℂ) f Z.zone / Translation.Reversal.evaluate (t:ℂ) g Z.zone).re)
    (hz : z = (Translation.Reversal.evaluate (t:ℂ) f' Z.zone / Translation.Reversal.evaluate (t:ℂ) g' Z.zone).re)
    (he : f ∅ = f' ∅) :
    Resolved x z (ceiling θ) R n a χ y d := by
  have h₁ := h.difference (d := d) geo hy (gross_nonneg ha) hm hv hs hx
  have h₂ := h'.difference (d := d) geo hy (gross_nonneg ha) hm hv hs hz
  rw [← he,abs_sub_comm] at h₂
  refine Or.inr ((mul_le_mul_of_nonneg_left (abs_sub_le x (f ∅).re z)
    (zero_le_one.trans hy)).trans ?_)
  rw [mul_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [gross_nonneg (θ := θ) (χ := χ) (b := b) (t := s) (n := n) ha,
    gross_sharp (θ := θ) (χ := χ) (n := n) ha hr hb]

theorem fair_double {s : ℝ} {g' f' : Finset Site → ℂ}
    (h : Bill m H U N₀ Z M t g f (feeAt L D) κ
      (tariff m H L κ*‖(t:ℂ)‖) (2*gross θ a χ b s n) (2*y))
    (h' : Bill m H U N₀ Z M t g' f' (feeAt L D) κ
      (tariff m H L κ*‖(t:ℂ)‖) (2*gross θ a χ b s n) (2*y))
    (geo : Geometry m H r u δ) (hy : 1 ≤ y) (hm : M.card ≤ n)
    (hr : 0 ≤ R) (hs : y*R ≤ 1) (ha : 0 ≤ a)
    (hb : 2*b*|s| ≤ R) (hv : 2*capacity H*(tariff m H L κ*‖(t:ℂ)‖) ≤ R/2)
    (hx : x = (Translation.Reversal.evaluate (t:ℂ) f Z.zone / Translation.Reversal.evaluate (t:ℂ) g Z.zone).re)
    (hz : z = (Translation.Reversal.evaluate (t:ℂ) f' Z.zone / Translation.Reversal.evaluate (t:ℂ) g' Z.zone).re)
    (he : f ∅ = f' ∅) :
    Resolved x z (ceiling θ) R n a χ y d := by
  have hY : 1 ≤ 2*y := by linarith only [hy]
  have heq : 2*y*(R/2) = y*R := by ring
  have hY' := heq.trans_le hs
  have hB := gross_nonneg (θ := θ) (χ := χ) (b := b) (t := s) (n := n) ha
  have hB' := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hB
  have h₁ := h.difference (d := d) geo hY hB' hm hv hY' hx
  have h₂ := h'.difference (d := d) geo hY hB' hm hv hY' hz
  rw [heq,show R/2*(2*y) = R*y by ring,mul_assoc 2 y,mul_assoc 2 (gross _ _ _ _ _ _)] at h₁ h₂
  have h₁ := le_of_mul_le_mul_left h₁ (by norm_num : (0:ℝ) < 2)
  have h₂ := le_of_mul_le_mul_left h₂ (by norm_num : (0:ℝ) < 2)
  rw [← he,abs_sub_comm] at h₂
  refine Or.inr ((mul_le_mul_of_nonneg_left (abs_sub_le x (f ∅).re z)
    (zero_le_one.trans hy)).trans ?_)
  rw [mul_add]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  linarith only [gross_nonneg (θ := θ) (χ := χ) (b := b) (t := s) (n := n) ha,
    gross_sharp (θ := θ) (χ := χ) (n := n) ha hr hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
