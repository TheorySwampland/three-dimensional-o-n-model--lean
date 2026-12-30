module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Integrable
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Work
import UniqueCFT.Selection.PotentialPair

/-! Aperture averaging of thermal work preserves positivity and weighted integrability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

theorem work_integrable (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => work (Surface.entropy τ) (exp x*z) t) (Potential.Power.law p) := by
  obtain ⟨_,hb,_⟩ := force_data hI τ
  have hs := Surface.strip τ
  refine mix_integrable (f := fun b => work (Surface.entropy τ) b t) hp
    ((measurable_work hI τ).comp (measurable_id.prodMk measurable_const))
    (C := (exp t + exp t)*Shoulder.force (Surface.entropy τ) (exp t) (exp t) (1/16)) ?_ hx
  intro b h
  exact (Shoulder.payment_bound hs hb (exp_pos t) (exp_pos t) h
    (by linarith only [h.2,pi_gt_three])).trans
    (mul_le_mul_of_nonneg_left
      (hb.mono hs.submod hs.site (exp_pos t) (exp_pos t) h ⟨by norm_num,le_rfl⟩ h.2)
      (add_pos (exp_pos _) (exp_pos _)).le)

theorem error_integrable (_hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) {a : ℝ} (ha : a ∈ Ioc 0 1) :
    Integrable (fun z => error (Surface.entropy τ) (exp x*z*a) t) (Potential.Power.law p) := by
  have hs := Surface.strip τ
  refine mix_integrable (f := fun b => error (Surface.entropy τ) (b*a) t) hp
    (measurable_soloError hs measurable_const (measurable_id.mul_const a))
    (C := 8*(|siteBound|+1)*exp t^2) ?_ hx
  intro b h
  exact abs_soloError hs _ ((mul_le_of_le_one_right h.1.le ha.2).trans (by linarith only [h.2]))

theorem half_integrable (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Integrable (fun z => error (Surface.entropy τ) (exp x*z/2) t) (Potential.Power.law p) := by
  simpa only [mul_one_div] using error_integrable hI τ hp hx t
    (a := 1/2) ⟨by norm_num,by norm_num⟩

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {α p x : ℝ}

open UniqueCFT.Selection.Loop
open Potential.Power (probability support)

theorem work_positive (_hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ mix p (fun b => work (Surface.entropy τ) b t) x := by
  let _ := probability hp
  apply integral_nonneg_of_ae
  filter_upwards [Potential.Power.support p] with z hz
  have hb := time_aperture hx hz
  exact UniqueCFT.Selection.WingMotion.payment_nonneg (Surface.strip τ)
    (exp_pos t) (exp t) hb.1 (by linarith only [hb.2,pi_gt_three])

theorem work_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) t := by
  let _ := probability hp
  have hm : Measurable (fun u => mix p (fun b => work (Surface.entropy τ) b u) x) := by
    have hm : Measurable (fun q : ℝ × ℝ => (exp x*q.2,q.1)) :=
      (measurable_snd.const_mul _).prodMk measurable_fst
    exact ((measurable_work hI τ).comp hm).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,hC,hc⟩ := linear hI τ
  apply Weighted.all (t := 0) _ ha hm
  refine weighted_between ha hm (weighted_linear ha C C) (weighted_linear ha C C) ?_ ?_
  · intro u
    exact le_trans (neg_nonpos.mpr (by positivity)) (work_positive hI τ hp hx u)
  intro u
  rw [show C+C*|u| = C*(1+|u|) by rw [mul_add,mul_one]]
  have he := integral_mono_ae (work_integrable hI τ hp hx u)
    (integrable_const (μ := Potential.Power.law p) (C*(1+|u|))) (by
      filter_upwards [Potential.Power.support p] with z hz
      exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (hc u _ (time_aperture hx hz))))
  rw [integral_const,probReal_univ,one_smul] at he
  exact he

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
