module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Mean.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the change of the hemisphere density under a small time
shift into the missing strip and the change on the overlap. Both terms
are nonnegative. The same splitting holds for compact windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction (radius)
open Sphere (weight_pos weight_integrable smooth_weight weight_le)
open Planar.Recovery.Plane (future)
open Sphere (test)
open scoped ContDiff

variable {s d Δ : ℝ}

theorem before (s : ℝ) (x : Point 2) : x - tick s ∈ future ↔ s < x 0 := by
  change 0 < (x - tick s) 0 ↔ _
  rw [Pi.sub_apply,tick_time,sub_pos]

def strip (d s : ℝ) (x : Point 2) :=
  ((fun x : Point 2 => x 0) ⁻¹' Ioc 0 s).indicator (Sphere.weight d) x

def tail (d s : ℝ) (x : Point 2) :=
  {x : Point 2 | s < x 0}.indicator (fun y => Sphere.weight d (y-tick s) - Sphere.weight d y) x

theorem tail_range (hd : d ∈ Icc (0:ℝ) 3) (hs : s ∈ Icc (0:ℝ) 1) (x : Point 2) :
    tail d s x ∈ Icc 0 (26*s * Sphere.weight d x) := by
  by_cases hx : s < x 0
  · have h := short hd hs (x := x-tick s) (by rw [Pi.sub_apply,tick_time]; exact sub_nonneg.mpr hx.le)
    rw [sub_add_cancel] at h
    rw [tail,indicator_of_mem (show x ∈ {y : Point 2 | s < y 0} from hx)]
    exact ⟨sub_nonneg.mpr h.1,by linarith only [h.2]⟩
  · have hh := hs.1
    rw [tail,indicator_of_notMem (show x ∉ {y : Point 2 | s < y 0} from hx)]
    exact ⟨le_rfl,mul_nonneg (by positivity) (weight_pos _ _).le⟩

def delay (d s : ℝ) (n : ℕ) : RealTest :=
  let f := fun x => Sphere.weight d (x+tick s)
  have hd : ContDiff ℝ ∞ (fun x => f x * curb n x) :=
    ((smooth_weight d).comp (contDiff_id.add contDiff_const)).mul (curb_smooth n)
  Mean.shifted (tick s) ((Upper.cut_compact f n).toSchwartzMap hd)

theorem delay_apply (d s : ℝ) (n : ℕ) (x : Point 2) :
    delay d s n x = Sphere.weight d x * curb n (x-tick s) := by
  change Sphere.weight d (x - tick s + tick s) * curb n (x - tick s) = _
  rw [sub_add_cancel]

def band (d s : ℝ) (n : ℕ) : RealTest :=
  let f := fun x => Sphere.weight d x * (1 - curb n (x - tick s))
  have hd : ContDiff ℝ ∞ (fun x => f x * curb n x) :=
    ((smooth_weight d).mul (contDiff_const.sub
      ((curb_smooth n).comp (contDiff_id.sub contDiff_const)))).mul (curb_smooth n)
  (Upper.cut_compact f n).toSchwartzMap hd

theorem band_apply (d s : ℝ) (n : ℕ) (x : Point 2) :
    band d s n x = Sphere.weight d x * (1 - curb n (x - tick s)) * curb n x := rfl

def difference (d s : ℝ) (n : ℕ) : RealTest :=
  Mean.shifted (tick s) (test d n) - delay d s n

theorem difference_apply (d s : ℝ) (n : ℕ) (x : Point 2) :
    difference d s n x = tail d s x * curb n (x-tick s) := by
  rw [difference,sub_apply,Mean.shifted_apply,delay_apply]
  have he (y : Point 2) : test d n y = Sphere.weight d y * curb n y := by
    change Sphere.cut d n y = _
    rw [Sphere.cut,curb,mul_assoc]
  rw [he,← sub_mul]
  by_cases hx : s < x 0
  · rw [tail,indicator_of_mem (show x ∈ {y : Point 2 | s < y 0} from hx)]
  rw [curb_zero (show (n:ℝ) * (x-tick s) 0 ≤ 1 from
    (mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg
      (not_lt.mp (mt (before s x).mp hx))).trans zero_le_one),mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Shift
