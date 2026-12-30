module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single bound on the spectral loss works for all temperatures,
all finite cubes and all pairs of separating records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum

open Filter Real MeasureTheory
open Equator.Prior (Cut)
open Equator.Prior.Amplitude.Schmidt (exp_power)

theorem bound {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (β : ℝ) {n Z A B T}, Cut n Z A B T →
      (∫ σ, Surface.excess β n Z A B T σ ^ p ∂(sample β n).toMeasure) ≤ C ^ p →
      ∀ᶠ k : ℕ in atTop, ∀ L : ℝ, 1 ≤ L → average β n k Z A B L ≤ K/L^p := by
  have hp' := zero_lt_one.trans hp
  let E := exp (p * log p - p)
  let K := 1 + (2 * E + 2 * C^p) * (8:ℝ)^p
  have he : 0 ≤ E := (exp_pos _).le
  have hc := rpow_nonneg hC p
  have h8 : 0 ≤ (8:ℝ)^p := by positivity
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨K,hk,?_⟩
  intro β n Z A B T c hm
  filter_upwards [fine β n A.card p] with k hk'
  intro L hL
  have hl := zero_lt_one.trans_le hL
  let v := L / 8
  have hv : 0 < v := by unfold v; positivity
  have hx : exp (-v) ≤ E / L^p * (8:ℝ)^p := by
    refine (exp_power hp' hv).trans_eq ?_
    rw [rpow_neg hv.le, div_rpow hl.le (by norm_num : (0:ℝ) ≤ 8), inv_div]
    ring
  rcases le_total (2 * log ((2:ℝ) ^ (A.card * k))) L with ht | ht
  · have hg := (count β (n := n) (Z := Z) (A := A) (B := B) ht).trans
      ((exp_le_exp.mpr (show -(L/2) ≤ -v by unfold v; linarith only [hl])).trans hx)
    refine hg.trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by
      unfold K
      linarith only [mul_nonneg he h8,mul_nonneg hc h8]) (rpow_nonneg hl.le _)
  have hr := record β c hv (show 4*(2*v) ≤ L by unfold v; linarith only) k
  have ho := mul_le_mul_of_nonneg_left (expect_level β c hp hv hm) (show 0 ≤ 2/v by positivity)
  have ht' : (2/v) * (C^p * v^(1-p)) = (2*C^p)/L^p * (8:ℝ)^p := by
    rw [rpow_sub hv,rpow_one]
    unfold v
    rw [div_rpow hl.le (by norm_num : (0:ℝ) ≤ 8)]
    field_simp
  rw [ht'] at ho
  refine hr.trans ((add_le_add
    (add_le_add (hk' L hL ht) (mul_le_mul_of_nonneg_left hx zero_le_two)) ho).trans_eq ?_)
  unfold K
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Volume.Spectrum
end
