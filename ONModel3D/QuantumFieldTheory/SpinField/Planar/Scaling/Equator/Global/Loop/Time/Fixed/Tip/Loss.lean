module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Subtracting the two tip profiles controls their discrepancy by
the difference of two projected forces. The missing ray has a favorable sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open Radial (bend split)

variable {a u r c d σ : ℝ} {p q : ℝ → ℝ} {S : Finset Sweep.Site → ℝ}

theorem sine_integrable (ha : 0 ≤ a) (hp : IntegrableOn p (Icc 0 a)) :
    IntervalIntegrable (fun θ => sin θ * p θ) volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
    (hp.continuousOn_mul continuous_sin.continuousOn isCompact_Icc)

theorem clip_integrable (S : Finset Sweep.Site → ℝ) (r : ℝ) (ha : 0 ≤ a)
    (hp : IntegrableOn p (Icc 0 a)) :
    IntervalIntegrable (fun θ => sin θ * (rootMean S r - p θ)) volume 0 a :=
  sine_integrable ha ((integrableOn_const (C := rootMean S r) isCompact_Icc.measure_lt_top.ne).sub hp)

theorem clip_sub (S : Finset Sweep.Site → ℝ) (r : ℝ) (ha : 0 ≤ a)
    (hp : IntegrableOn p (Icc 0 a)) (hq : IntegrableOn q (Icc 0 a)) :
    clip S r a p - clip S r a q = r^2 * ∫ θ in (0:ℝ)..a, sin θ * (q θ - p θ) := by
  rw [clip,clip,← mul_sub,← intervalIntegral.integral_sub (clip_integrable S r ha hp)
    (clip_integrable S r ha hq)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  ring

theorem clip_loss (S : Finset Sweep.Site → ℝ) (σ : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hau : 3*a/2 ≤ u) (hu : u ≤ π/2)
    (hp : IntegrableOn p (Icc 0 u)) (hq : IntegrableOn q (Icc 0 u))
    (hc : c ≤ d) (hn : ∀ θ ∈ Icc 0 u, p θ ≤ q θ) :
    clip S r a p - clip S r a q ∈ Icc 0
      (2*r*(split q r d σ u - split p r c σ u)) := by
  have ha' : a ≤ u := by linarith only [ha,hau]
  have hu' := ha.trans ha'
  have hi {f : ℝ → ℝ} (hf : IntegrableOn f (Icc 0 u)) :
      IntervalIntegrable (fun θ => sin (u-θ)*f θ) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu').mpr
      (hf.continuousOn_mul (by fun_prop) isCompact_Icc)
  have he := spread ha hau hu (hq.sub hp) (fun θ hθ => sub_nonneg.mpr (hn θ hθ))
  simp only [Pi.sub_apply,bend,mul_sub] at he
  rw [intervalIntegral.integral_sub (hi hq) (hi hp)] at he
  rw [clip_sub S r ha (hp.mono_set (Icc_subset_Icc_right ha'))
    (hq.mono_set (Icc_subset_Icc_right ha'))]
  constructor
  · refine mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ha ?_)
    intro θ hθ
    exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith only [hθ.2,hu,ha',ha]))
      (sub_nonneg.mpr (hn θ (Icc_subset_Icc_right ha' hθ)))
  · simp only [mul_sub]
    have hh := mul_le_mul_of_nonneg_left hc
      (sin_nonneg_of_nonneg_of_le_pi hu' (hu.trans (half_le_self pi_pos.le)))
    unfold Radial.split bend
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),
      mul_le_mul_of_nonneg_left hh hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
