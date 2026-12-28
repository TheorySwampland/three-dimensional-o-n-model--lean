module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Difference
import Mathlib.Tactic.Ring

/-! A signed smooth approximation is the average of one repeated
long difference. At every scale used here the long step absorbs
the original radius without changing the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude amplitude_pos)

private theorem centered_integral {Z : Type} [MeasurableSpace Z]
    (hb : 1 ≤ b) (hs : 1 ≤ s) (π : Measure Z) {F : Site → Z → ℝ}
    (hf : ∀ x, Integrable (F x) π)
    (hu : ∀ u ∈ box s, (∫ z, |((fwdDiff u)^[b] fun x => F x z) 0| ∂π) ≤ A) :
    (∫ z, |K b s (fun x => F x z) - K b 1 (fun x => F x z)| ∂π) ≤ A := by
  let G (u : Site) (a : Z) := |((fwdDiff u)^[b] fun x => F x a) 0|
  have hg (u) : Integrable (G u) π := (Smoothing.integrable_iter hf u b 0).abs
  simp only [Smoothing.unit hb]
  refine (integral_mono ((Smoothing.integrable_K b s hf).sub (hf 0)).abs
    ((integrable_finsetSum (box (s - 1)) (fun u _ => hg u)).const_mul
      (((box (s - 1)).card : ℝ)⁻¹)) (fun z => Smoothing.centered_le b hs (fun x => F x z))).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun u _ => hg u)]
  have ht : box (s - 1) ⊆ box s :=
    monotone_nat_of_le_succ Pressure.box_succ (Nat.sub_le _ _)
  have he := Finset.sum_le_card_nsmul (box (s - 1)) (fun u => ∫ z, G u z ∂π) A
    (fun u h => hu u (ht h))
  refine (mul_le_mul_of_nonneg_left he (inv_pos.mpr (Smoothing.card_pos hs)).le).trans_eq ?_
  rw [nsmul_eq_mul, inv_mul_cancel_left₀ (Smoothing.card_pos hs).ne']

theorem Long.error (h : Long ν b A) (hb : 1 ≤ b)
    (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) :
    (∫ σ, detail ν r d o b s 1 σ ∂(Collar.localLaw o d).toMeasure) ≤
      A * (((r + b * s : ℕ) : ℝ) / d) ^ b * (amplitude ν d / amplitude ν r) := by
  let π := (Collar.localLaw o d).toMeasure.prod (base ν (box r))
  have hf (x : Site) : Integrable (fun a => table ν r d o x a - 1) π :=
    ((continuous_table _ _ _ _ _).sub continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he := centered_integral hb hs π hf (h o r d s hr hd hu)
  simp only [centered_kernel hb hs, centered_kernel hb le_rfl, sub_sub_sub_cancel_right] at he
  rw [integral_detail]
  exact he

def costFactor (A : ℝ) (b : ℕ) := A * (2 * (b : ℝ)) ^ b

theorem Long.error_scaled (h : Long ν b A) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 ≤ A) (hb : 1 ≤ b) (hr : 1 ≤ r) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) (ht : r ≤ b * s) :
    (∫ σ, detail ν r d o b s 1 σ ∂(Collar.localLaw o d).toMeasure) ≤
      costFactor A b * (amplitude ν d / amplitude ν r) * ((s : ℝ) / d) ^ b := by
  have hv : (↑(r + b * s : ℕ) : ℝ) ≤ 2 * (b : ℝ) * s := by
    exact_mod_cast (show r + b * s ≤ 2 * b * s by rw [mul_assoc]; omega)
  refine (h.error hb hr hd o hs hu).trans ?_
  have he := pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right hv (Nat.cast_nonneg d)) b
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha)
    (div_pos (amplitude_pos hν d) (amplitude_pos hν r)).le).trans_eq ?_
  rw [mul_div_assoc (2 * (b : ℝ)), mul_pow, costFactor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
