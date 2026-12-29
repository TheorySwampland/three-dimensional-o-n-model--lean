module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Small
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the charge of short secants at a single center. A
sixteenth of the measured length pays at most a quarter of the arm
allowance, leaving a further quarter for the two polygon errors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

variable {v Q : ℝ}

theorem charge_nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) (t : ℝ) : 0 ≤ charge (entropy ν) α p t :=
  (Signal.weighted (Plane.strip hν) (Plane.reflection hν) ha (Prefix.straight hν ha t) hp).2

private theorem slope_price (hq : 1000 ≤ Q) (hv : v ∈ Ioc (0:ℝ) 1)
    (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    v^(1/4:ℝ) * (angle Q (v/16))^(-p) ≤ 4*coefficient Q := by
  have hw : v/16 ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hv.1 (by norm_num),by linarith only [hv.2]⟩
  have hu := Index.angular hq hw hp
  refine (mul_le_mul_of_nonneg_left hu (rpow_nonneg hv.1.le (1/4:ℝ))).trans ?_
  rw [mul_left_comm,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (slope_ratio hv) (coefficient_nonneg _)

private theorem one (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hr : Rule (entropy ν) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (h : Budget (entropy ν) α p t A) (hv : v ∈ Ioc (0:ℝ) 1) :
    v^(1/4:ℝ)*smooth α (arm (entropy ν) v) t ≤
      4*coefficient Q * charge (entropy ν) α p t + (1/2:ℝ)*A := by
  have hs := Plane.strip hν
  have hy := Prefix.straight hν ha t
  have hw : v/16 ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hv.1 (by norm_num),by linarith only [hv.2]⟩
  have hd := hr.size hw
  have hf := Signal.slope hs (Plane.reflection hν) ha hy hp hd
  have hl := Compare.hard hs ha hv.1 hd.1 hy
  have hx := Solo.smooth_mono ha (Prefix.secant hν ha hv.1 t)
    (hf.1.add hl.1) (secant_le hs hd.1.le hv.1)
  rw [Solo.smooth_sum hf.1 hl.1] at hx
  have hi := hr.split _ hw _ hv (by linarith only [hv.1]) _ hp _ _ h
  refine (mul_le_mul_of_nonneg_left (hx.trans (add_le_add hf.2 hi))
    (rpow_nonneg hv.1.le _)).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (slope_price hr.large hv hp) (charge_nonneg hν ha hp t))
    (split_arm hv (zero_le_one.trans h.one))

theorem absorbed (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hr : Rule (entropy ν) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384)) (t : ℝ) :
    Budget (entropy ν) α p t ((2+8*coefficient Q)*(1+charge (entropy ν) α p t)) := by
  let Z := charge (entropy ν) α p t
  let B := peak (entropy ν) α t
  have hz : 0 ≤ Z := charge_nonneg hν ha hp t
  have h := budget hν ha hz
  have hb : B ≤ 4*coefficient Q * Z + (1/2:ℝ)*(1+Z+B) := by
    let : Nonempty (Ioc (0:ℝ) 1) := ⟨⟨1,zero_lt_one,le_rfl⟩⟩
    exact ciSup_le fun v => one hν ha hr hp h v.property
  have hh : 1+Z+B ≤ (2+8*coefficient Q)*(1+Z) := by
    linarith only [hb,coefficient_nonneg Q]
  refine ⟨h.one.trans hh,h.signal.trans hh,fun u hu => ?_⟩
  exact (h.arm u hu).trans (mul_le_mul_of_nonneg_left hh (rpow_nonneg hu.1.le _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
