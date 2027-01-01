module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two continuous signals on a common closed ball encode the source and
the drift of the endpoint coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}


def extent (w : Window) := max 1 (4*w.L)

theorem extent_pos (w : Window) : 0 < extent w :=
  zero_lt_one.trans_le (le_max_left ..)

abbrev Disc (w : Window) := ↥(Metric.closedBall (0 : Point 2) (extent w))

abbrev State (w : Window) := C(Disc w,ℝ) × C(Disc w,ℝ)

def pin (w : Window) : C(Point 2,Disc w) where
  toFun y := ⟨(extent w / max (extent w) ‖y‖) • y,by
    have hp := extent_pos w
    have hh := hp.trans_le (le_max_left (extent w) ‖y‖)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hp hh),div_mul_eq_mul_div,div_le_iff₀ hh]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) hp.le⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.div (continuous_const.max continuous_norm)
      (fun y => ((extent_pos w).trans_le (le_max_left _ ‖y‖)).ne')).smul continuous_id) _

theorem pin_mem {y : Point 2} (hy : ‖y‖ ≤ extent w) : (pin w y).val = y := by
  change (extent w / max (extent w) ‖y‖) • y = y
  rw [max_eq_left hy,div_self (extent_pos w).ne',one_smul]

theorem pinned (w : Window) : Family (fun b : C(Disc w,ℝ) => fun y => b (pin w y)) := by
  refine ⟨fun b => b.continuous.comp (pin w).continuous,fun y => ?_,fun K _ => ?_⟩
  · exact (ContinuousMap.evalCLM ℝ (M := ℝ) (pin w y)).contDiff
  let p : C(K,Disc w) := ⟨fun y => pin w y.val,(pin w).continuous.comp continuous_subtypeVal⟩
  exact (ContinuousMap.compCLM ℝ ℝ p).contDiff

def input (w : Window) (b : State w) (y : Point 2) := cut w.f y * b.1 (pin w y)

theorem input_family (w : Window) : Family (input w) :=
  (Family.constant (cut_smooth w.f).continuous).mul ((pinned w).pre contDiff_fst)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
