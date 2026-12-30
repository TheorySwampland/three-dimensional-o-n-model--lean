module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Absorb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the polygon errors into the thermal charge, using the same rule at every temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection (timeKernel_nonneg)
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}

theorem peak_nonneg (_hI : Input) (τ : Length.Band) (ha : 0 < α) (t : ℝ) :
    0 ≤ peak (Surface.entropy τ) α t := by
  apply Real.iSup_nonneg
  exact fun v => mul_nonneg (rpow_nonneg v.property.1.le _)
    (smooth_nonneg ha (fun u => (Edge.arm_bounds (Surface.strip τ) v.property.1 u).1) t)

theorem at_peak (hI : Input) (τ : Length.Band) (ha : 0 < α)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    smooth α (arm (Surface.entropy τ) v) t ≤ v^(-1/4:ℝ)*peak (Surface.entropy τ) α t := by
  let F (u : Ioc (0:ℝ) 1) := (u:ℝ)^(1/4:ℝ) * smooth α (arm (Surface.entropy τ) u) t
  have h : BddAbove (range F) := by
    refine ⟨smooth α (straightLog (Surface.entropy τ)) t,forall_mem_range.mpr fun u => ?_⟩
    have hp := Edge.arm_bounds (Surface.strip τ) u.property.1
    apply (mul_le_of_le_one_left (smooth_nonneg ha (fun s => (hp s).1) t)
      (rpow_le_one u.property.1.le u.property.2 (by norm_num : (0:ℝ) ≤ 1/4))).trans
    exact integral_mono (Drift.Prefix.secant hI τ ha u.property.1 t) (Drift.Prefix.straight hI τ ha t)
      fun z => mul_le_mul_of_nonneg_left (hp _).2 (timeKernel_nonneg ha z)
  rw [neg_div,rpow_neg hv.1.le,le_inv_mul_iff₀ (rpow_pos_of_pos hv.1 _)]
  exact le_ciSup h (⟨v,hv⟩ : Ioc (0:ℝ) 1)

theorem budget (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hz : 0 ≤ charge (Surface.entropy τ) α p t) :
    Budget (Surface.entropy τ) α p t (1+charge (Surface.entropy τ) α p t+peak (Surface.entropy τ) α t) := by
  have hh := peak_nonneg hI τ ha t
  refine ⟨by linarith,by linarith,fun v hv => ?_⟩
  exact (at_peak hI τ ha hv t).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (add_nonneg zero_le_one hz)) (rpow_nonneg hv.1.le _))

end

section

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Retained
open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Equator.Loop.Probe.Straight Equator.Window.Pulse

variable {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

variable {v Q : ℝ}

theorem charge_nonneg (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (t : ℝ) : 0 ≤ charge (Surface.entropy τ) α p t :=
  (Signal.weighted (Surface.strip τ) (Surface.entropy_reflection τ) ha (Drift.Prefix.straight hI τ ha t) hp).2

private theorem slope_price (hq : 1000 ≤ Q) (hv : v ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    v^(1/4:ℝ) * (angle Q (v/16))^(-p) ≤ 4*coefficient Q := by
  have hw : v/16 ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hv.1 (by norm_num),by linarith only [hv.2]⟩
  have hu := Index.angular hq hw hp
  refine (mul_le_mul_of_nonneg_left hu (rpow_nonneg hv.1.le (1/4:ℝ))).trans ?_
  rw [mul_left_comm,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (slope_ratio hv) (coefficient_nonneg _)

private theorem one (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hr : Rule (Surface.entropy τ) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (h : Budget (Surface.entropy τ) α p t A) (hv : v ∈ Ioc (0:ℝ) 1) :
    v^(1/4:ℝ)*smooth α (arm (Surface.entropy τ) v) t ≤
      4*coefficient Q * charge (Surface.entropy τ) α p t + (1/2:ℝ)*A := by
  have hs := Surface.strip τ
  have hy := Drift.Prefix.straight hI τ ha t
  have hw : v/16 ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hv.1 (by norm_num),by linarith only [hv.2]⟩
  have hd := hr.size hw
  have hf := Signal.slope hs (Surface.entropy_reflection τ) ha hy hp hd
  have hl := Compare.hard hs ha hv.1 hd.1 hy
  have hx := Equator.Loop.Time.Solo.smooth_mono ha (Drift.Prefix.secant hI τ ha hv.1 t)
    (hf.1.add hl.1) (secant_le hs hd.1.le hv.1)
  rw [Solo.smooth_sum hf.1 hl.1] at hx
  have hi := hr.split _ hw _ hv (by linarith only [hv.1]) _ hp _ _ h
  refine (mul_le_mul_of_nonneg_left (hx.trans (add_le_add hf.2 hi))
    (rpow_nonneg hv.1.le _)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (slope_price hr.large hv hp) (charge_nonneg hI τ ha hp t))
    (split_arm hv (zero_le_one.trans h.one))

theorem absorbed (hI : Input) (τ : Length.Band) (ha : 0 < α)
    (hr : Rule (Surface.entropy τ) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384)) (t : ℝ) :
    Budget (Surface.entropy τ) α p t ((2+8*coefficient Q)*(1+charge (Surface.entropy τ) α p t)) := by
  let Z := charge (Surface.entropy τ) α p t
  let B := peak (Surface.entropy τ) α t
  have hz : 0 ≤ Z := charge_nonneg hI τ ha hp t
  have h := budget hI τ ha hz
  have hb : B ≤ 4*coefficient Q * Z + (1/2:ℝ)*(1+Z+B) := by
    let : Nonempty (Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
    exact ciSup_le fun v => one hI τ ha hr hp h v.property
  have hh : 1+Z+B ≤ (2+8*coefficient Q)*(1+Z) := by
    linarith only [hb,coefficient_nonneg Q]
  refine ⟨h.one.trans hh,h.signal.trans hh,fun u hu => ?_⟩
  exact (h.arm u hu).trans (mul_le_mul_of_nonneg_left hh (rpow_nonneg hu.1.le _))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Retained
end
