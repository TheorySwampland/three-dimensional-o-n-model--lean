module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Density
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Write the delay as a compactly supported integral of the kernel over a time segment starting at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

variable {F G : Frame} {w w' : Window}

def Joint (F : Frame) (w : Window) (σ : ℝ) :=
  Continuous (fun p : ℝ × Point 2 => Seam.k F w p.1 σ p.2)

def piece (F : Frame) (w : Window) (t σ : ℝ) (x : Point 2) :=
  ∫ v in (0:ℝ)..log (D σ x), Seam.k F w (v+t) σ x

def slice (F : Frame) (w : Window) (n t σ : ℝ) (x : Point 2) :=
  mask n σ x * Delay.piece F w t σ x

theorem total (F : Frame) (w : Window) (n t σ : ℝ) :
    Seam.B F w n t σ = ∫ x, slice F w n t σ x := by
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  unfold slice piece
  rw [intervalIntegral.integral_comp_add_right (fun v => Seam.k F w v σ x),
    zero_add,add_comm (log (D σ x)) t]
  rfl

theorem time_continuous (hσ : 0 ≤ σ) :
    Continuous (fun x => log (D σ x)) := by
  have hh : Continuous Source.quadratic := Equator.Quiet.Sphere.smooth_radius.continuous.div_const 4
  exact Continuous.log (f := D σ) (by unfold D Q; exact continuous_const.add (continuous_const.mul hh)) (fun x => (D_pos hσ x).ne')

theorem Joint.path (h : Joint F w σ) (x : Point 2) (t : ℝ) :
    Continuous (fun v => Seam.k F w (v+t) σ x) :=
  Continuous.comp h ((continuous_id.add continuous_const).prodMk continuous_const)

theorem Joint.piece (h : Joint F w σ) (hσ : 0 ≤ σ) (t : ℝ) :
    Continuous (piece F w t σ) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x v => Seam.k F w (v+t) σ x)
    (Continuous.comp h ((continuous_snd.add continuous_const).prodMk continuous_fst))
    (time_continuous hσ)

theorem Joint.integrable (h : Joint F w σ) (hb : Band m n σ) (t : ℝ) :
    Integrable (slice F w n t σ) := by
  have ha : Continuous (atPoint σ) :=
    (continuous_const (y := -√σ)).smul (continuous_id : Continuous (id : Point 2 → Point 2))
  have hc : Continuous (slice F w n t σ) :=
    ((Source.Cap.window_smooth n).continuous.comp ha).mul (h.piece hb.pos.le t)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Point 2)
    (exp (4*m/5)))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (hb.support (left_ne_zero_of_mul (show mask n σ x * Delay.piece F w t σ x ≠ 0 from hx))).2

theorem duration_bound {f : ℝ → ℝ} (ht : 0 ≤ t) (h : ∀ v ∈ Icc 0 t, |f v| ≤ K) :
    |∫ v in (0:ℝ)..t, f v| ≤ K*t := by
  rw [← Real.norm_eq_abs]
  simpa only [sub_zero,abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := 0) (b := t)
      (C := K) fun v hv => by
        rw [Set.uIoc_of_le ht] at hv
        rw [Real.norm_eq_abs]
        exact h v ⟨hv.1.le,hv.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
