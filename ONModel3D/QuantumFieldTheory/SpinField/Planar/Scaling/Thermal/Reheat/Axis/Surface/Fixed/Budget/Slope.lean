module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! A lower bound for the radial slope, followed by a budget estimate
using the positive mass before an interior label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open Solo (signal q)
variable {α p x : ℝ}

open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Power (law support probability)

theorem order (hIn : Surface.Drift.Input) (τ : Length.Band) (t : ℝ) :
    AntitoneOn (fun β => freeSlope (Surface.entropy τ) β t) (Ioc (0:ℝ) (1/16)) := by
  obtain ⟨_,_,hc,_,hw⟩ := hIn.panel τ
  have hi := Radial.unit_force (Surface.partition τ) (Surface.strip τ) (Surface.entropy_reflection τ)
    (Surface.Rim.exterior τ) hc hw
  exact Radial.ordered (Surface.strip τ) (Surface.entropy_reflection τ) hi (by norm_num) t

theorem pair_pos (hIn : Surface.Drift.Input) (τ : Length.Band) (t : ℝ) :
    0 ≤ pairLog (Surface.entropy τ) t := by
  obtain ⟨_,_,h⟩ := Surface.Drift.Bound.pair_at hIn τ
  exact (h t).1

theorem error_pos (_hIn : Surface.Drift.Input) (τ : Length.Band) (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ Solo.error (Surface.entropy τ) (exp x) t :=
  Sweep.Shoulder.soloError_nonneg (Surface.strip τ) (Surface.entropy_reflection τ)
    (Surface.Rim.exterior τ) (exp_pos t) (exp_pos x) (by linarith only [hx,pi_gt_three])

theorem reserve_pos (hIn : Surface.Drift.Input) (τ : Length.Band) (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ reserve (Surface.entropy τ) x t := add_nonneg (pair_pos hIn τ _) (error_pos hIn τ hx _)

theorem slope_floor (hIn : Surface.Drift.Input) (τ : Length.Band) (hx : exp x ≤ 1/16) (t : ℝ) :
    -(4*reserve (Surface.entropy τ) x t) ≤ freeSlope (Surface.entropy τ) (exp x) t := by
  have hn := Solo.Profile.nonneg (Surface.strip τ) (f := Solo.retain (exp x)) (by
    intro θ _
    unfold Solo.retain
    split <;> norm_num) t
  rw [Solo.Reserve.retained _ (exp_pos x)] at hn
  have hh := mul_le_of_le_one_left (pair_pos hIn τ t) (by linarith only [hx] : exp x ≤ 1)
  unfold reserve Solo.error
  exact le_trans (by linarith only [hn,hh,pair_pos hIn τ t])
    (Surface.Drift.Solo.lower hIn τ ⟨exp_pos x,hx⟩ t)

theorem driver_eq (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    driver (Surface.entropy τ) p x t =
      π * mix p (fun b => freeSlope (Surface.entropy τ) b t) x + 2*π*motion (Surface.entropy τ) p x t := by
  have hf := Surface.Drift.Solo.Reserve.slope_integrable hIn τ hp hx t
  have hw := Surface.Drift.Solo.work_integrable hIn τ hp hx t
  unfold driver motion mix flux
  rw [integral_add (hf.const_mul π) (hw.const_mul (2*π)),integral_const_mul,integral_const_mul]

theorem endpoint_le (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    freeSlope (Surface.entropy τ) (exp x) t ≤
      mix p (fun b => freeSlope (Surface.entropy τ) b t) x := by
  let _ := probability hp
  have hh := integral_mono_ae (integrable_const (freeSlope (Surface.entropy τ) (exp x) t))
    (Surface.Drift.Solo.Reserve.slope_integrable hIn τ hp hx t)
    ((support p).mono fun z hz => order hIn τ t (time_aperture hx hz)
      ⟨exp_pos _,hx⟩ (mul_le_of_le_one_right (exp_pos x).le hz.2))
  simpa only [integral_const,probReal_univ,one_smul,mix] using hh

theorem driver_abs (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    |driver (Surface.entropy τ) p x t| ≤ driver (Surface.entropy τ) p x t + 8*π*reserve (Surface.entropy τ) x t := by
  have hd := mul_le_mul_of_nonneg_left
    ((slope_floor hIn τ hx t).trans (endpoint_le hIn τ hp hx t)) pi_pos.le
  have hw : 0 ≤ motion (Surface.entropy τ) p x t := Surface.Drift.Solo.work_positive hIn τ hp hx t
  have hh := mul_nonneg pi_pos.le hw
  have hr := mul_nonneg pi_pos.le (reserve_pos hIn τ hx t)
  rw [driver_eq hIn τ hp hx]
  exact abs_le.mpr ⟨by linarith only [hd,hh],by linarith only [hr]⟩


theorem budget_one (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) : 1 ≤ budget (Surface.entropy τ) p x t :=
  ((le_add_of_nonneg_right (action_nonneg hIn τ hp hx t)).trans
    (le_add_of_nonneg_right (reserve_pos hIn τ hx t))).trans
    (le_add_of_nonneg_right (abs_nonneg _))

theorem driver_le (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    |driver (Surface.entropy τ) p x t| ≤ budget (Surface.entropy τ) p x t :=
  le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one
    (action_nonneg hIn τ hp hx t)) (reserve_pos hIn τ hx t))

theorem action_le (hIn : Surface.Drift.Input) (τ : Length.Band) (_hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Equator.Loop.Time.Fixed.action (Surface.entropy τ) p x t ≤ budget (Surface.entropy τ) p x t :=
  ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right (reserve_pos hIn τ hx t))).trans
    (le_add_of_nonneg_right (abs_nonneg _))

theorem angle_le (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    angleRate (Surface.entropy τ) p (t,x) ≤ budget (Surface.entropy τ) p x t :=
  (le_add_of_nonneg_left (add_nonneg (retained_nonneg hIn τ p t)
    (Surface.Drift.Solo.work_positive hIn τ hp hx t))).trans (action_le hIn τ hp hx t)

theorem slope_bound (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) {b : ℝ} (hb : b ∈ Ioc (0:ℝ) (exp x)) (t : ℝ) :
    |freeSlope (Surface.entropy τ) b t| ≤ 8*(b/exp x)^(-p)*budget (Surface.entropy τ) p x t := by
  let _ := probability hp
  let v := b/exp x
  let G := fun z => freeSlope (Surface.entropy τ) (exp x*z) t
  let R := reserve (Surface.entropy τ) x t
  have hv : v ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb.1 (exp_pos _),(div_le_one (exp_pos _)).mpr hb.2⟩
  have hm : AntitoneOn G (Ioc 0 1) := fun _ hl _ hu h =>
    order hIn τ t (time_aperture hx hl) (time_aperture hx hu)
      (mul_le_mul_of_nonneg_left h (exp_pos _).le)

  have hn (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : 0 ≤ G z + 4*R := by
    have hh := hm hz (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hz.2
    have hg : G 1 = freeSlope (Surface.entropy τ) (exp x) t := by simp [G]
    rw [hg] at hh
    exact neg_le_iff_add_nonneg.mp ((slope_floor hIn τ hx t).trans hh)
  have hi : Integrable G (Potential.Power.law p) := Surface.Drift.Solo.Reserve.slope_integrable hIn τ hp hx t
  have h := «prefix» hp hv (hi.add (integrable_const (4*R))) hn
    (fun _ h₁ _ h₂ h₃ => add_le_add (hm h₁ h₂ h₃) le_rfl)
  simp only [Pi.add_apply] at h
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
  have hb' : v^p ∈ Ioc (0:ℝ) 1 :=
    ⟨rpow_pos_of_pos hv.1 _,rpow_le_one hv.1.le hv.2 hp.le⟩
  have hs := Equator.Loop.Time.Fixed.isolate (reserve_pos hIn τ hx t) (action_nonneg hIn τ hp hx t)
    (Surface.Drift.Solo.work_positive hIn τ hp hx t) hb' (hn v hv) (driver_eq hIn τ hp hx t) h
  have hg : G v = freeSlope (Surface.entropy τ) b t := by
    unfold G v
    rw [mul_div_cancel₀ _ (exp_pos _).ne']
  rw [hg] at hs
  change v^p*|freeSlope (Surface.entropy τ) b t| ≤ 8*budget (Surface.entropy τ) p x t at hs
  rw [rpow_neg hv.1.le,mul_comm 8,mul_assoc]
  exact (le_inv_mul_iff₀ hb'.1).mpr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed
end
