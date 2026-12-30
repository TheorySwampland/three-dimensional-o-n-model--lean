module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Coordinates
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Major
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-! The energy of a density is at most the planar energy of its integral
along the time axis, because dropping the time coordinate brings two points
closer. The planar energy of a bounded integrable function is finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical MeasureTheory Set
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis (Turn.Event)
open Rigid.Special.Axis.Reading (event event_preserving)
open scoped ENNReal

variable {q Δ : ℝ} {m m' : Plane → ℝ} {F : Point 2 → ℝ}

/-- The planar energy. -/
def flat (q : ℝ) (m : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ p : Plane, ∫⁻ p' : Plane, ‖p-p'‖ₑ ^ (-q) * (‖m p‖ₑ * ‖m p'‖ₑ)

theorem flat_mono (h : ∀ p, ‖m p‖ₑ ≤ ‖m' p‖ₑ) : flat q m ≤ flat q m' :=
  lintegral_mono fun p => lintegral_mono fun p' => by
    gcongr
    · exact h p
    · exact h p'

theorem flat_smul (r : ℝ) : flat q (fun p => r * m p) = ‖r‖ₑ^2 * flat q m := by
  rw [flat, flat, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr fun p' => ?_
  rw [eNorm_mul, eNorm_mul]
  ring

theorem near_lt_top (hq : q < 2) :
    ∫⁻ u in Metric.closedBall (0 : Plane) 1, ‖u‖ₑ ^ (-q) < ∞ := by
  have hi := ((Rigid.Special.Axis.Transfer.plane_weight_locallyIntegrable hq).integrableOn_isCompact
    (isCompact_closedBall (0 : Plane) 1)).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_congr_ae ?_).le hi
  filter_upwards [(Measure.ae_ne volume (0 : Plane)).filter_mono ae_restrict_le] with u hu
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
    ← ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hu), ofReal_norm]

/-- A bounded integrable function has finite planar energy. -/
theorem flat_lt_top (hq : 0 < q) (hq' : q < 2) (hm : Measurable m) (hi : Integrable m) {B : ℝ}
    (hB : ∀ p, |m p| ≤ B) : flat q m < ∞ := by
  let K : ℝ≥0∞ := ENNReal.ofReal B * (∫⁻ u in Metric.closedBall (0 : Plane) 1, ‖u‖ₑ ^ (-q)) +
    ∫⁻ p, ‖m p‖ₑ
  have hK : K < ∞ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (near_lt_top hq'),hi.hasFiniteIntegral⟩
  have hmB (p : Plane) : ‖m p‖ₑ ≤ ENNReal.ofReal B := by
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hB p)
  let k (u : Plane) : ℝ≥0∞ := (Metric.closedBall (0 : Plane) 1).indicator (fun u => ‖u‖ₑ ^ (-q)) u
  have hk : Measurable k := (by fun_prop : Measurable fun u : Plane => ‖u‖ₑ ^ (-q)).indicator
    Metric.isClosed_closedBall.measurableSet
  have hin (p : Plane) : ∫⁻ p', ‖p-p'‖ₑ ^ (-q) * ‖m p'‖ₑ ≤ K := by
    have hp (p' : Plane) : ‖p-p'‖ₑ ^ (-q) * ‖m p'‖ₑ ≤ ENNReal.ofReal B * k (p-p') + ‖m p'‖ₑ := by
      by_cases hu : p-p' ∈ Metric.closedBall (0 : Plane) 1
      · rw [show k (p-p') = _ from indicator_of_mem hu _, mul_comm (ENNReal.ofReal B)]
        exact (mul_le_mul_right (hmB p') _).trans le_self_add
      · refine le_trans ?_ le_add_self
        refine mul_le_of_le_one_left zero_le ?_
        have h₁ : 1 ≤ ‖p-p'‖ := (not_le.mp (by simpa [Metric.mem_closedBall] using hu)).le
        refine ENNReal.rpow_le_one_of_one_le_of_neg ?_ (neg_lt_zero.mpr hq)
        rw [← ofReal_norm]
        exact ENNReal.one_le_ofReal.mpr h₁
    calc _ ≤ ∫⁻ p', (ENNReal.ofReal B * k (p-p') + ‖m p'‖ₑ) := lintegral_mono hp
      _ = ENNReal.ofReal B * (∫⁻ p', k (p-p')) + ∫⁻ p', ‖m p'‖ₑ := by
          rw [lintegral_add_right _ hm.eNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = K := by
          rw [lintegral_sub_left_eq_self k p, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  calc flat q m ≤ ∫⁻ p, ‖m p‖ₑ * K := by
        refine lintegral_mono fun p => ?_
        rw [show (∫⁻ p', ‖p-p'‖ₑ ^ (-q) * (‖m p‖ₑ * ‖m p'‖ₑ)) =
          ‖m p‖ₑ * ∫⁻ p', ‖p-p'‖ₑ ^ (-q) * ‖m p'‖ₑ by
            rw [← lintegral_const_mul' _ _ (by simp)]
            exact lintegral_congr fun p' => by ring]
        exact mul_le_mul_right (hin p) _
    _ = (∫⁻ p, ‖m p‖ₑ) * K := lintegral_mul_const _ hm.eNorm
    _ < ∞ := ENNReal.mul_lt_top hi.hasFiniteIntegral hK

/-- The energy is bounded by the planar energy of the integral in time. -/
theorem energy_le_flat (hΔ : 0 < Δ) (hF : Measurable F)
    (h : ∀ p : Plane, ∫⁻ t : ℝ, ‖F (event.symm (t,p))‖ₑ ≤ ‖m p‖ₑ) :
    ENNReal.ofReal (energy Δ F) ≤ flat (2*Δ) m := by
  let e := event
  have hpm : MeasurePreserving (Prod.map e e) (volume : Measure (Point 2 × Point 2)) volume :=
    event_preserving.prod event_preserving
  let g (x : ℝ × Plane) : ℝ≥0∞ := ‖F (e.symm x)‖ₑ
  have hg : Measurable g := (hF.comp e.symm.continuous.measurable).eNorm
  let k (p p' : Plane) : ℝ≥0∞ := ‖p-p'‖ₑ ^ (-(2*Δ))
  have hk : Measurable fun x : Plane × Plane => k x.1 x.2 := by
    dsimp only [k]
    fun_prop
  have hK (x : Point 2 × Point 2) : ‖Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2‖ₑ ≤
      k (e x.1).2 (e x.2).2 * (g (e x.1) * g (e x.2)) := by
    rw [eNorm_mul, eNorm_mul, mul_assoc]
    dsimp only [g]
    rw [e.symm_apply_apply, e.symm_apply_apply]
    refine mul_le_mul_left ?_ _
    have hr := Rigid.Special.Axis.Transfer.norm_sub_le_event_radius (e x.1).1 (e x.2).1 (e x.1).2 (e x.2).2
    rw [show event.symm ((e x.1).1,(e x.1).2) = x.1 from e.symm_apply_apply _,
      show event.symm ((e x.2).1,(e x.2).2) = x.2 from e.symm_apply_apply _] at hr
    rw [Real.eNorm_of_nonneg (powerKernel_nonneg _ _ _), Collision.powerKernel, neg_mul]
    have hr₀ : 0 ≤ Critical.Interaction.radius (x.1-x.2) := Real.sqrt_nonneg _
    have hu : ‖(e x.1).2 - (e x.2).2‖ₑ ≤ ENNReal.ofReal (Critical.Interaction.radius (x.1-x.2)) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hr
    rcases hr₀.eq_or_lt with hz | hz
    · rw [← hz, ENNReal.ofReal_zero] at hu
      dsimp only [k]
      rw [nonpos_iff_eq_zero.mp hu, ENNReal.zero_rpow_of_neg (by linarith only [hΔ])]
      exact le_top
    · dsimp only [k]
      rw [← ENNReal.ofReal_rpow_of_pos hz, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hu (by positivity))
  let G (p : Plane) : ℝ≥0∞ := ∫⁻ t : ℝ, g (t,p)
  have hG : Measurable G := hg.lintegral_prod_left'
  have hswap {c : Plane → ℝ≥0∞} (hc : Measurable c) :
      (∫⁻ y : ℝ × Plane, c y.2 * g y) = ∫⁻ p, c p * G p := by
    refine (lintegral_prod_symm' _ ((hc.comp measurable_snd).mul hg)).trans (lintegral_congr fun p => ?_)
    exact lintegral_const_mul (c p) (f := fun t => g (t,p)) (hg.comp (measurable_id.prodMk measurable_const))
  let C (p : Plane) : ℝ≥0∞ := ∫⁻ p', k p p' * G p'
  have hC : Measurable C := (hk.mul (hG.comp measurable_snd)).lintegral_prod_right'
  calc ENNReal.ofReal (energy Δ F)
      ≤ ∫⁻ x : Point 2 × Point 2, ‖Collision.powerKernel Δ x.1 x.2 * F x.1 * F x.2‖ₑ :=
        (Real.ofReal_le_eNorm _).trans (eNorm_integral_le_lintegral_eNorm _)
    _ ≤ ∫⁻ x : Point 2 × Point 2, k (e x.1).2 (e x.2).2 * (g (e x.1) * g (e x.2)) := lintegral_mono hK
    _ = ∫⁻ w : (ℝ × Plane) × (ℝ × Plane), k w.1.2 w.2.2 * (g w.1 * g w.2) := by
        have hh : Measurable fun w : (ℝ × Plane) × (ℝ × Plane) => k w.1.2 w.2.2 * (g w.1 * g w.2) :=
          (hk.comp (by fun_prop : Measurable fun w : (ℝ × Plane) × (ℝ × Plane) => (w.1.2,w.2.2))).mul
            ((hg.comp measurable_fst).mul (hg.comp measurable_snd))
        exact hpm.lintegral_comp hh
    _ = ∫⁻ x : ℝ × Plane, C x.2 * g x := by
        have hh : Measurable fun w : (ℝ × Plane) × (ℝ × Plane) => k w.1.2 w.2.2 * (g w.1 * g w.2) :=
          (hk.comp (by fun_prop : Measurable fun w : (ℝ × Plane) × (ℝ × Plane) => (w.1.2,w.2.2))).mul
            ((hg.comp measurable_fst).mul (hg.comp measurable_snd))
        refine (lintegral_prod _ hh.aemeasurable).trans (lintegral_congr fun x => ?_)
        rw [show C x.2 = ∫⁻ y : ℝ × Plane, k x.2 y.2 * g y from
          (hswap (hk.comp (measurable_const.prodMk measurable_id))).symm, mul_comm,
          ← lintegral_const_mul' _ _ eNorm_ne_top]
        exact lintegral_congr fun y => by ring
    _ = ∫⁻ p, C p * G p := hswap hC
    _ ≤ _ := by
        refine lintegral_mono fun p => ?_
        rw [mul_comm]
        refine (lintegral_const_mul (G p) (f := fun p' => k p p' * G p')
          ((hk.comp (measurable_const.prodMk measurable_id)).mul hG)).symm.le.trans ?_
        refine lintegral_mono fun p' => ?_
        calc G p * (k p p' * G p') = k p p' * (G p * G p') := by ring
          _ ≤ _ := mul_le_mul_right (mul_le_mul' (h p) (h p')) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
