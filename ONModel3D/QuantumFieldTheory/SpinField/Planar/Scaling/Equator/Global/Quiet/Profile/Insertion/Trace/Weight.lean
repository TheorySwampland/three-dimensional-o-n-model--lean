module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When the outer cutoff contains both holes, changing their
common radius produces exactly the same annular coefficient at
each end. The formula is pointwise on the original lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed

variable {F : Frame} {L u v : ℝ} {w : Site}

theorem traceWeight_split (hu : 0 < u) (hL : ‖F.position w‖ + 4*u ≤ L) (z : Site) :
    F.traceWeight L u w z = F.clip L z - F.clip u z - F.clip u (z-w) := by
  rw [traceWeight,clip,clip,clip,position_sub]
  by_cases h : ‖F.position z‖ ≤ L
  · rw [cut_one (by linarith only [hu,hL,norm_nonneg (F.position w)]) h]
    ring
  have he : 4*u ≤ ‖F.position z - F.position w‖ := by
    have ht := norm_add_le (F.position z - F.position w) (F.position w)
    rw [sub_add_cancel] at ht
    linarith only [h,hL,ht]
  rw [cut_zero hu (by linarith only [h,hL,norm_nonneg (F.position w)] :
    4*u ≤ ‖F.position z‖),cut_zero hu he]
  ring

theorem traceWeight_sub (hu : 0 < u) (hv : u ≤ v)
    (hL : ‖F.position w‖ + 4*v ≤ L) (z : Site) :
    F.traceWeight L u w z - F.traceWeight L v w z =
      (F.clip v - F.clip u) z + (F.clip v - F.clip u) (z-w) := by
  rw [traceWeight_split hu (by linarith only [hv,hL] : ‖F.position w‖ + 4*u ≤ L),
    traceWeight_split (hu.trans_le hv) hL,Pi.sub_apply,Pi.sub_apply]
  ring

theorem traceSum_sub (hu : 0 < u) (hv : u ≤ v) (hL : ‖F.position w‖ + 4*v ≤ L) :
    F.traceSum L u w - F.traceSum L v w =
      (∑ z ∈ box (F.extent L), (F.clip v - F.clip u) z * F.traceTerm w z) +
      ∑ z ∈ box (F.extent L), (F.clip v - F.clip u) (z-w) * F.traceTerm w z := by
  rw [traceSum,traceSum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [← sub_mul,traceWeight_sub hu hv hL,add_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
