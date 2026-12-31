module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Driver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance.Apron
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrate the omitted central cap against the same angle and
time cutoff on all thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Quiet

open Filter Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner.Saturation (armSecant)
open UniqueCFT.Selection.WingMotion (charge_nonneg)
open Loop Loop.Probe Loop.Time

variable {ρ : ProbabilityMeasure ℝ}
    {T p x a : ℝ}

private theorem retained_slope (_hIn : Surface.Drift.Input) (τ : Length.Band)
    (hp : 0 < p) (ha : 0 < a) (hq : 0 < Solo.q p 1 a) (t : ℝ) :
    Straight.slope (Surface.entropy τ) a t ≤ (Solo.q p 1 a)⁻¹ * Equator.Loop.Time.Fixed.retained (Surface.entropy τ) p t := by
  have hs := Surface.strip τ
  have hlaw : Solo.signal (Surface.entropy τ) (Solo.retain (2*a)) t =
      ∫ θ in Ioo a (π/2), Inner.fullProfile (Surface.entropy τ) (exp t) θ := by
    have h := Solo.Reserve.retained (Surface.entropy τ) (mul_pos two_pos ha) t
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at h
  rw [Straight.Side.slope_profile hs (Surface.entropy_reflection τ) ha.le,← hlaw,Equator.Loop.Time.Fixed.retained]
  have hl := Solo.Profile.integrable hs (f := Solo.retain (2*a))
    (Solo.retain_measurable measurable_const measurable_id)
    (B := 1) (fun θ _ => by unfold Solo.retain; split <;> norm_num) t
  have hr := Solo.Profile.integrable hs (f := Solo.q p 1)
    (Solo.q_measurable measurable_const measurable_const measurable_id)
    (fun _ h => Solo.q_bound p one_pos h) t
  unfold Solo.signal
  rw [← integral_const_mul]
  refine setIntegral_mono_on hl (hr.const_mul _) measurableSet_Ioo ?_
  intro θ hθ
  have hn := mul_nonneg zero_le_two (charge_nonneg hs (exp_pos t)
    ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩)
  have hqθ : 0 ≤ Solo.q p 1 θ := by
    unfold Solo.q
    exact le_min (rpow_nonneg (div_nonneg hθ.1.le zero_le_one) _) zero_le_one
  have hcompare : Solo.retain (2*a) θ ≤ (Solo.q p 1 a)⁻¹ * Solo.q p 1 θ := by
    rw [Solo.retain,mul_div_cancel_left₀ _ two_ne_zero]
    split
    · rename_i h
      rw [inv_mul_eq_div,le_div_iff₀ hq,one_mul]
      unfold Solo.q
      exact min_le_min (rpow_le_rpow (div_nonneg ha.le zero_le_one)
        (div_le_div_of_nonneg_right h.le zero_le_one) hp.le) le_rfl
    · exact mul_nonneg (inv_nonneg.mpr hq.le) hqθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcompare hn

theorem short_price (hIn : Surface.Drift.Input)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (π/2)) :
    ∃ j : ℕ, ∃ K ≥ 0, ∀ τ : Length.Band, ∀ s n,
      test ρ T n s (fun R r => omitted (Surface.entropy τ) R r a j) ≤
        K*(1+∫ u in (0:ℝ)..T, Equator.Loop.Time.Fixed.budget (Surface.entropy τ) p x (s+u)) := by
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 :=
    hρ.mono fun _ h => ⟨lt_trans (by norm_num) h.1,h.2⟩
  have hq : 0 < Solo.q p 1 a := by
    unfold Solo.q
    exact lt_min (rpow_pos_of_pos (div_pos ha.1 one_pos) _) one_pos
  obtain ⟨η,C,hη,hC,hapron⟩ := Surface.Fixed.Advance.apron hIn
  let w := min (1/512:ℝ) (η/64)
  have hw : 0 < w := lt_min (by norm_num) (div_pos hη (by norm_num))
  have hw' : w ≤ 1/512 := min_le_left _ _
  have hwη : 128*(w/2) ≤ η := by linarith only [min_le_right (1/512:ℝ) (η/64)]
  obtain ⟨j,hj⟩ := Turn.index T hw
  let A := 48*angleWidth
  let D := 2*(Solo.q p 1 a)⁻¹
  let E := (1-cos a)⁻¹*(C*(128*(w/2))^(3/4/32:ℝ))
  have hA : 0 ≤ A := mul_nonneg (by norm_num) angleWidth_pos.le
  have hD : 0 ≤ D := mul_nonneg zero_le_two (inv_nonneg.mpr hq.le)
  have hE : 0 ≤ E := by
    unfold E
    exact mul_nonneg (inv_nonneg.mpr (Front.speed_pos ha.1 ha.2).le)
      (mul_nonneg hC (rpow_nonneg (by positivity) _))
  refine ⟨j,A*(D+E),mul_nonneg hA (add_nonneg hD hE),?_⟩
  intro τ s n
  let S := Surface.entropy τ
  have hs := Surface.strip τ
  let Y := Equator.Loop.Time.Fixed.budget S p x
  have hY : IntervalIntegrable (fun u => Y (s+u)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_left] using
      (Surface.Fixed.budget_integrable hIn τ hp hx s (s+T)).comp_add_left s
  have hy (t : ℝ) : 0 ≤ Y t := zero_le_one.trans (Surface.Fixed.budget_one hIn τ hp hx t)
  have hI : 0 ≤ ∫ u in (0:ℝ)..T, Y (s+u) :=
    intervalIntegral.integral_nonneg hT.le fun _ _ => hy _
  have hread : Turn.reading S T a w s ≤ D * ∫ u in (0:ℝ)..T, Y (s+u) := by
    rw [Turn.reading,intervalIntegral.integral_of_le hT.le,← integral_const_mul]
    refine setIntegral_mono_on
      (Front.core_observed hs a w (Turn.window_scale s T)).integrable
      (hY.1.const_mul D) measurableSet_Ioc ?_
    intro u _
    let t := s+u
    change Front.core S a w (exp t) ≤ D*Y t
    have hw₂ : 0 < 2*w := mul_pos two_pos hw
    have hcore := Straight.core_secant hs ha.1.le hw₂ t
    rw [mul_div_cancel_left₀ _ two_ne_zero,← Straight.split hs ha.1.le hw₂.le t] at hcore
    have hfront : 0 ≤ armSecant (Straight.front S a t) (2*w) :=
      div_nonneg ((Straight.front_law hs ha.1.le t).limit_nonneg hw₂.le) hw₂.le
    have hret : Equator.Loop.Time.Fixed.retained S p t ≤ Y t :=
      ((le_add_of_nonneg_right (Surface.Drift.Solo.work_positive hIn τ hp hx t)).trans
        (le_add_of_nonneg_right (Surface.Drift.profile_order hIn τ hp hx t))).trans (Surface.Fixed.action_le hIn τ hp hx t)
    calc
      _ ≤ 2*Straight.slope S a t := by linarith only [hcore,hfront]
      _ ≤ D*Equator.Loop.Time.Fixed.retained S p t := by
        simpa only [D,mul_assoc] using
          mul_le_mul_of_nonneg_left (retained_slope hIn τ hp ha.1 hq t) zero_le_two
      _ ≤ D*Y t := mul_le_mul_of_nonneg_left hret hD
  have hl := Turn.length_pos s hw
  have hratio : Turn.length s w / exp s ≤ 1/1024 := by
    rw [Turn.length_ratio]
    linarith only [hw']
  have hcharge := hapron τ (exp_pos s) hl hratio (by rwa [Turn.length_ratio]) le_rfl
    (exp_le_exp.mpr (le_add_of_nonneg_right hT.le))
  rw [Turn.length_ratio] at hcharge
  refine (Turn.integral_test hs hρ' ha.1 ha.2 hw j hj n s).trans ?_
  rw [Turn.integral_price hs]
  have hpay := mul_le_mul_of_nonneg_left ((Front.log_bill hs hl.le s T).trans hcharge)
    (inv_nonneg.mpr (Front.speed_pos ha.1 ha.2).le)
  refine (mul_le_mul_of_nonneg_left (add_le_add hread hpay) hA).trans ?_
  let I := ∫ u in (0:ℝ)..T, Y (s+u)
  change A*(D*I+E) ≤ A*(D+E)*(1+I)
  rw [mul_assoc A (D+E) (1+I)]
  apply mul_le_mul_of_nonneg_left _ hA
  change D*I+E ≤ (D+E)*(1+I)
  nlinarith only [hD,mul_nonneg hE (show 0 ≤ I from hI)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Advance
end
