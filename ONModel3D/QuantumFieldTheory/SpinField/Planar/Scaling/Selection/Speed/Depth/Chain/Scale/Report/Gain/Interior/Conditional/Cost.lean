module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the step, terminal, and quadratic costs on the enlarged window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior

open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem expense (κ : ℝ) (J a r : ℕ) {C₀ H : ℝ} (hC₀ : 0 < C₀) (hH : 1 ≤ H) :
    ∃ C > (0 : ℝ), ∃ b : ℕ, ∀ (N₀ N s : ℕ) {t d : ℝ}, N₀ + 2 ≤ 2 * J →
      1 ≤ t → 0 < d → d ≤ 1 →
      (s : ℝ) ≤ C₀ * (H + 3) * (1 + (N : ℝ) + (1 - Real.log d)) →
      t ≤ C₀ * (1 - Real.log d) →
      t * Variation.cost κ J a N₀ (Tree.combine s r) d +
        (4 * ((1 + (N : ℝ)) ^ 2 * d ^ 2) + Variation.cost κ J a N₀ s d) + d ^ 2 ≤
        C * (1 + (N : ℝ)) ^ b * d ^ (7 / 4 : ℝ) := by
  have hH' : 1 ≤ H + 3 := by linarith only [hH]
  have hW : 0 < C₀ * (H + 3) := mul_pos hC₀ (zero_lt_one.trans_le hH')
  obtain ⟨C₁, hC₁, b₁, hcost₁⟩ := Variation.window_cost κ J a r hW
  obtain ⟨C₂, hC₂, b₂, hcost₂⟩ := Variation.window_cost κ J a 0 hW
  let b := max 2 (max b₁ b₂)
  refine ⟨C₁ + C₂ + 5, by positivity, b, fun N₀ N s t d hN ht₁ hd hd' hs ht => ?_⟩
  have hlog : 0 ≤ 1 - Real.log d := by linarith only [Real.log_nonpos hd.le hd']
  have hwindow : C₀ * (1 - Real.log d) ≤ C₀ * (H + 3) * (1 - Real.log d) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀.le hH') hlog
  have hstep := hcost₁ N₀ N s hN (zero_le_one.trans ht₁) hd hd' hs (ht.trans hwindow)
  have hend := hcost₂ N₀ N s hN zero_le_one hd hd' hs (ht₁.trans (ht.trans hwindow))
  rw [show Tree.combine s 0 = s by simp [Tree.combine, width], one_mul] at hend
  let w := 1 + (N : ℝ)
  let v := d ^ (7 / 4 : ℝ)
  have hw : 1 ≤ w := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hv : 0 ≤ v := Real.rpow_nonneg hd.le _
  have hd₂ : d ^ 2 ≤ v := by
    rw [← Real.rpow_ofNat d 2]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by norm_num)
  have hw₁ : w ^ b₁ ≤ w ^ b := pow_le_pow_right₀ hw ((le_max_left _ _).trans (le_max_right _ _))
  have hw₂ : w ^ b₂ ≤ w ^ b := pow_le_pow_right₀ hw ((le_max_right _ _).trans (le_max_right _ _))
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw₁ hC₁.le) hv)
  have hend' := hend.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw₂ hC₂.le) hv)
  have hquad : 4 * (w ^ 2 * d ^ 2) ≤ 4 * (w ^ b * v) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ hw (le_max_left _ _)) hd₂
      (sq_nonneg _) (pow_nonneg hw₀ _)) (by norm_num)
  have hsmall : d ^ 2 ≤ w ^ b * v :=
    hd₂.trans (le_mul_of_one_le_left hv (one_le_pow₀ hw))
  calc
    _ ≤ C₁ * w ^ b * v + (4 * (w ^ b * v) + C₂ * w ^ b * v) + w ^ b * v :=
      add_le_add (add_le_add hstep' (add_le_add hquad hend')) hsmall
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior
end
