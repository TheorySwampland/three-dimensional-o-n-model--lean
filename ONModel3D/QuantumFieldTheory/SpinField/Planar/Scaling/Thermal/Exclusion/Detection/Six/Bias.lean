module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Marginal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A power bias of degree strictly less than the six-pair exponent
still leaves a vanishing probability. Choose the radius ratio before
the lattice scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open Filter MeasureTheory StatisticalMechanics Stress.Fixed.Gap
open NonGaussian (betaChi)
open Delete.Bond (restrict)
open scoped Classical

variable {a d C ε : ℝ}

private theorem decay (hd : d < a) (hC : 0 ≤ C) (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ r : ℝ in atTop, ∀ t L : ℕ, 1 ≤ t → 64 * (64*t) ≤ L → r ≤ (L:ℝ)/t →
      ∀ q : ℝ, q ≤ M * ((t:ℝ)/L)^a → C * ((L:ℝ)/t)^d * q ≤ ε := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hd)).const_mul (C*M)
  rw [mul_zero] at ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually_le_const hε)
  filter_upwards [eventually_ge_atTop R] with r hr t L ht hL hl q hq
  have hx : 0 < (L:ℝ)/t := div_pos (by exact_mod_cast (show 0 < L by omega))
    (Nat.cast_pos.mpr ht)
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans (le_trans (le_of_eq ?_)
    (hR _ (hr.trans hl)))
  rw [show (t:ℝ)/L = ((L:ℝ)/t)⁻¹ by rw [inv_div],Real.inv_rpow hx.le,← Real.rpow_neg hx.le,
    mul_mul_mul_comm C,← Real.rpow_add hx,show d + -a = -(a-d) by ring]

theorem BandBound.joint_small (h : BandBound a) (hd : d < a) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64*(64*t) ≤ L → r ≤ (L:ℝ)/t →
      C * ((L:ℝ)/t)^d * (Delete.Bond.law (fun _ => betaChi)
        (punctured t (4*L))).toMeasure.real (three t L 0 ∩ three t L 1) ≤ ε := by
  obtain ⟨M,_,hm⟩ := h
  filter_upwards [decay hd hC hε M] with r hr
  filter_upwards [hm,eventually_ge_atTop 1] with t h ht L hL hl
  rw [joint_mass]
  exact hr t L ht hL hl _ (h L hL)

theorem BandBound.joint (h : BandBound a) (hd : d < a) (hC : 0 ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64*(64*t) ≤ L → r ≤ (L:ℝ)/t →
      C * ((L:ℝ)/t)^d * (Delete.Bond.law (fun _ => betaChi)
        (punctured t (4*L))).toMeasure.real (three t L 0 ∩ three t L 1) ≤ 1/8 :=
  h.joint_small hd hC (by norm_num)

theorem BoundAll.joint_small (h : BoundAll a) (hd : d < a) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ᶠ t : ℕ in atTop, ∀ u : ℕ, t ≤ u → u ≤ 4*t →
      ∀ L : ℕ, 64*(64*t) ≤ L → r ≤ (L:ℝ)/t → ∀ n : ℕ, 4*L ≤ n →
      C * ((L:ℝ)/t)^d * (Delete.Bond.law (fun _ => betaChi) (punctured t n)).toMeasure.real
        (restrict (Arm.window u L) ⁻¹' {ω | BadSix (64*t) L ω}) ≤ ε := by
  obtain ⟨M,_,hm⟩ := h
  filter_upwards [decay hd hC hε M] with r hr
  filter_upwards [hm,eventually_ge_atTop 1] with t h ht u hu hu' L hL hl n hn
  rw [marginal]
  exact hr t L ht hL hl _ (h u hu hu' L hL n hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
