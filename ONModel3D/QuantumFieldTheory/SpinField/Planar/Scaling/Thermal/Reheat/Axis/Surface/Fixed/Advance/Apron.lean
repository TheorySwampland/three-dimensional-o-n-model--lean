module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Apron
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common cutoff and charge bound for the straight apron.
Each constituent contributes a nonnegative term to the measured
charge of the combined plane law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance

open Filter Set MeasureTheory Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Arm.Slot (charge charge_nonneg)
open Equator.Arm.Slot.Step.Apron (W tube' window_tube' window_W initial W_subset)
open Surface.Rim.Series (coeff coeff_pos charge_read laws monotone shoulders)

theorem apron (h : Surface.Drift.Input) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧ ∀ (τ : Length.Band) {N a r₁ r₂ : ℝ}, 0 < N → 0 < a →
      a/N ≤ 1/1024 → 128*(a/N) ≤ η → N ≤ r₁ → N ≤ r₂ →
      charge (entropy τ) (W N a) (tube' r₁ a) (tube' r₂ a \ tube' r₁ a) ≤
        K*(128*(a/N))^(3/4/32:ℝ) := by
  by_contra! hu
  choose b N a r₁ r₂ hN ha hl hδ h₁ h₂ hv using fun n : ℕ =>
    hu (1/((n:ℝ)+1)) ((n:ℝ)/coeff n) (by positivity)
      (div_nonneg (Nat.cast_nonneg _) (coeff_pos n).le)
  obtain ⟨_,_,p⟩ := h.panels
  have hs := shoulders b h.block h.amplitude p (show (0:ℝ) < 3/4 by norm_num) (by norm_num)
  obtain ⟨δ,D,h₀,_,hD⟩ := Equator.Quiet.apron (laws b).submod (monotone b) (laws b).site
    (by norm_num : (0:ℝ) < 3/4/32) hs.2
  obtain ⟨n,hn⟩ := exists_nat_gt (max D (1/δ))
  have hd : 128*(a n/N n) ≤ δ := by
    have hn' : 1/δ < (n:ℝ) := (le_max_right ..).trans_lt hn
    refine (hδ n).trans ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [(div_lt_iff₀ h₀).mp hn',h₀]
  have hw := initial (hN n) (ha n) (hl n) (h₁ n) (h₂ n)
  have hr := (charge_read b (window_W (N n) (a n)) hw.input hw.output).one n
    (fun i => charge_nonneg (strip (b i)).submod (window_W ..) hw.output
      (hw.away.symm.mono_left (W_subset (hN n) (ha n) (hl n))))
  have hc := hD (hN n) (ha n) (hl n) hd (h₁ n) (h₂ n)
  have h₂ := mul_lt_mul_of_pos_left (hv n) (coeff_pos n)
  rw [← mul_assoc,show coeff n * ((n:ℝ)/coeff n) = n by field_simp [(coeff_pos n).ne']] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ((le_max_left D (1/δ)).trans hn.le)
    (Real.rpow_nonneg (show 0 ≤ 128*(a n/N n) from
      mul_nonneg (by norm_num) (div_nonneg (ha n).le (hN n).le)) (3/4/32:ℝ))
  exact h₂.not_ge (hr.trans (hc.trans h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance
end
