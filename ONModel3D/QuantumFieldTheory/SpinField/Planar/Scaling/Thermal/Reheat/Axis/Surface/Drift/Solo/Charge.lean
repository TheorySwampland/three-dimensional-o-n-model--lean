module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Local
import Mathlib.Tactic.Linarith
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Charge

/-! Pass the thermal angular allowance through the smoothed aperture average and charge both profiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x : ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Selection.WingMotion (charge_nonneg)

variable {α B C t : ℝ} {f : ℝ → ℝ → ℝ}

theorem signal_bound (hI : Input) (τ : Length.Band) (ha : 0 < α)
    {g : ℝ → ℝ} (hm : Measurable g) (hb : ∀ θ ∈ Ioo (0:ℝ) (π/2), |g θ| ≤ B) (t : ℝ) :
    smooth α (signal (Surface.entropy τ) g) t ≤ B*smooth α (straightLog (Surface.entropy τ)) t := by
  have hs := Surface.strip τ
  have hr := Surface.entropy_reflection τ
  have h := Drift.Prefix.straight hI τ ha t
  rw [← smooth_scale]
  exact smooth_mono ha (Signal.weighted hs hr ha h hm hb) (h.scale B)
    (fun u => (le_abs_self _).trans (Profile.upper hs hr hm hb u))

theorem panel (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1) (hf : Measurable (Function.uncurry f))
    (hb : ∀ b ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioo (0:ℝ) (π/2), |f b θ| ≤ B)
    (hn : ∀ b ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Ioo (0:ℝ) (π/2), 0 ≤ f b θ)
    (hc : ∀ θ ∈ Ioo (0:ℝ) (π/2),
      mix p (fun b => f b θ) x ≤ C * cap p (exp x) θ) (t : ℝ) :
    Integrable (fun z => smooth α (signal (Surface.entropy τ) (f (exp x*z))) t)
      (Potential.Power.law p) ∧
    (∫ z, smooth α (signal (Surface.entropy τ) (f (exp x*z))) t ∂Potential.Power.law p) ≤
      C * smooth α (signal (Surface.entropy τ) (cap p (exp x))) t := by
  have hs := Surface.strip τ
  have hr := Surface.entropy_reflection τ
  have hy := Drift.Prefix.straight hI τ ha t
  let F (z : ℝ) := signal (Surface.entropy τ) (f (exp x*z))
  have hm : Measurable (Function.uncurry F) :=
    Profile.measurable hs (f := fun y : ℝ × ℝ => f (exp x*y.1))
      (hf.comp ((measurable_fst.fst.const_mul (exp x)).prodMk measurable_snd)) measurable_snd
  have he (z : ℝ) (hz : z ∈ Ioc 0 1) :
      (∀ u, 0 ≤ F z u) ∧ Weighted α (F z) t ∧
      smooth α (F z) t ≤ B*smooth α (straightLog (Surface.entropy τ)) t := by
    have hz' := time_aperture hx hz
    have hf' : Measurable (f (exp x*z)) :=
      hf.comp (show Measurable (fun θ : ℝ => (exp x*z,θ)) by fun_prop)
    exact ⟨Profile.nonneg hs (hn _ hz'),Signal.weighted hs hr ha hy hf' (hb _ hz'),
      signal_bound hI τ ha hf' (hb _ hz') t⟩
  obtain ⟨hi,hj,hk⟩ := commute ha hp hm he
  refine ⟨hj,?_⟩
  change (∫ z, smooth α (F z) t ∂Potential.Power.law p) ≤ _
  have hm' : Measurable (cap p (exp x)) :=
    cap_measurable measurable_const measurable_const measurable_id
  have hb' : ∀ θ ∈ Ioo (0:ℝ) (π/2), |cap p (exp x) θ| ≤ 1 :=
    fun _ h => cap_bound p (exp_pos x) h
  rw [← hk,← smooth_scale]
  refine smooth_mono ha hi ((Signal.weighted hs hr ha hy hm' hb').scale C) ?_
  intro u
  obtain ⟨_,hi',he'⟩ := Exchange.signal_mix hs hp hx hf hb u
  change mix p (fun b => signal (Surface.entropy τ) (f b) u) x ≤ C * signal (Surface.entropy τ) (cap p (exp x)) u
  rw [he',signal,← integral_const_mul]
  refine setIntegral_mono_on hi' ((Profile.integrable hs hm' hb' u).const_mul C)
    measurableSet_Ioo ?_
  intro θ hθ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _ hθ) (mul_nonneg zero_le_two
    (charge_nonneg hs (exp_pos u) ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x α δ C : ℝ} {d : ℝ → ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Equator.Window.Pulse

theorem arm_nonneg (_hI : Input) (τ : Length.Band) (ha : 0 < α) (t : ℝ) :
    0 ≤ smooth α (Tube.arm (Surface.entropy τ) 1) t :=
  smooth_nonneg ha (Side.arm_nonneg (Surface.strip τ)) _

theorem Local.commute (hI : Input) (τ : Length.Band) (h : Local (Surface.entropy τ) α δ C)
    (ha : 0 < α) (hC : 0 ≤ C) (hp : 0 < p) (hx : exp x ≤ δ) (hx' : exp x ≤ 1)
    (hd : Local.admissible d) (hm : Measurable d) (t : ℝ) :
    Weighted α (fun u => mix p (fun b => error (Surface.entropy τ) (d b) u) x) t ∧
    Integrable (fun z => smooth α (error (Surface.entropy τ) (d (exp x*z))) t) (Potential.Power.law p) ∧
    smooth α (fun u => mix p (fun b => error (Surface.entropy τ) (d b) u) x) t =
      ∫ z, smooth α (error (Surface.entropy τ) (d (exp x*z))) t ∂Potential.Power.law p := by
  let F := fun z => error (Surface.entropy τ) (d (exp x*z))
  have hs := Surface.strip τ
  have hf : Measurable (Function.uncurry F) :=
    measurable_soloError hs (measurable_exp.comp measurable_snd)
      (hm.comp (measurable_fst.const_mul (exp x)))
  let A := 1 + smooth α (Tube.arm (Surface.entropy τ) 1) t
  let Y := smooth α (straightLog (Surface.entropy τ)) t
  refine Equator.Loop.Time.Solo.commute ha hp hf (C := C*(A+64*Y+1*Y)) ?_
  intro z hz
  have hb := hd.mem (time_aperture hx' hz)
  obtain ⟨hw,hu⟩ := h _ (hd.mem (time_aperture hx hz)) t
  refine ⟨fun u => Shoulder.soloError_nonneg hs (Surface.entropy_reflection τ)
    (Surface.Rim.exterior τ) (exp_pos u) hb.1
    (hb.2.trans_lt (by linarith only [pi_gt_three])),hw,hu.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) hC
  · exact mul_le_of_le_one_left (add_nonneg zero_le_one (arm_nonneg hI τ ha t))
      (rpow_le_one hb.1.le hb.2 (by norm_num))
  · exact signal_bound hI τ ha (far_measurable measurable_const measurable_id)
      (fun _ hθ => far_bound hb hθ) t
  · exact signal_bound hI τ ha (near_measurable measurable_const measurable_id)
      (fun _ hθ => near_bound hb hθ) t

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Solo
open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics

variable {p x α δ C : ℝ} {d : ℝ → ℝ}

open UniqueCFT.Selection UniqueCFT.Selection.Loop
open Equator.Window.Pulse

theorem Local.paid (hI : Input) (τ : Length.Band) (h : Local (Surface.entropy τ) α δ C)
    (ha : 0 < α) (hC : 0 ≤ C) (hp : 0 < p) (hx : exp x ≤ δ) (hx' : exp x ≤ 1)
    (hd : Local.admissible d) (hm : Measurable d)
    (hf : ∀ θ > 0, mix p (fun b => Equator.Loop.Time.Solo.far (d b) θ) x ≤ 10000*p*cap p (exp x) θ)
    (hn : ∀ θ > 0, mix p (fun b => Equator.Loop.Time.Solo.near (d b) θ) x ≤ (exp x)^(1/12:ℝ)*cap p (exp x) θ)
    (t : ℝ) : Paid (Surface.entropy τ) α C p x d t := by
  obtain ⟨hw,hi,he⟩ := Drift.Solo.Local.commute hI τ h ha hC hp hx hx' hd hm t
  refine ⟨hw,?_⟩
  rw [he]
  have hfar (b : ℝ) (hb : b ∈ Ioc 0 1) (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
      0 ≤ Equator.Loop.Time.Solo.far (d b) θ := by
    unfold Equator.Loop.Time.Solo.far
    split
    · exact div_nonneg (hd.mem hb).1.le hθ.1.le
    exact le_rfl
  have hnear (b : ℝ) (_ : b ∈ Ioc 0 1) (θ : ℝ) (hθ : θ ∈ Ioo 0 (π/2)) :
      0 ≤ Equator.Loop.Time.Solo.near (d b) θ := by
    unfold Equator.Loop.Time.Solo.near
    split
    · exact rpow_nonneg hθ.1.le _
    exact le_rfl
  obtain ⟨h₁,h₁'⟩ := panel (f := fun b => Equator.Loop.Time.Solo.far (d b)) hI τ ha hp hx'
    (far_measurable (hm.comp measurable_fst) measurable_snd)
    (fun _ hb _ hθ => far_bound (hd.mem hb) hθ) hfar (fun _ hθ => hf _ hθ.1) t
  obtain ⟨h₂,h₂'⟩ := panel (f := fun b => Equator.Loop.Time.Solo.near (d b)) hI τ ha hp hx'
    (near_measurable (hm.comp measurable_fst) measurable_snd)
    (fun _ hb _ hθ => near_bound (hd.mem hb) hθ) hnear (fun _ hθ => hn _ hθ.1) t
  let A := 1 + smooth α (Tube.arm (Surface.entropy τ) 1) t
  have hA : 0 ≤ A := add_nonneg zero_le_one (arm_nonneg hI τ ha t)
  obtain ⟨h₃,h₃'⟩ := eighth hp (exp_pos x)
  have hv := h₃.mul_const A
  refine (integral_mono_ae hi (((hv.add h₁).add h₂).const_mul C) ?_).trans ?_
  · filter_upwards [Potential.Power.support p] with z hz
    have hb := time_aperture hx hz
    have hu := (h _ (hd.mem hb) t).2
    have hpow := rpow_le_rpow (hd.mem hb).1.le (hd _ hb.1).2 (by norm_num : (0:ℝ) ≤ 1/8)
    exact hu.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hpow hA) le_rfl) le_rfl) hC)
  rw [integral_const_mul,integral_add' (hv.add h₁) h₂,integral_add' hv h₁,integral_mul_const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₃' hA) h₁') h₂') hC

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Solo
end
