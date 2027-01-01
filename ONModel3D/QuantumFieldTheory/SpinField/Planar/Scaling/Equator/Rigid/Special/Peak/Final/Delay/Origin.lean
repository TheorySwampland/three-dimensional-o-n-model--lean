module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the stationary leading test by the nearby positive-curvature law beyond the short-distance region. -/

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

variable {L c u : ℝ} {z : Point 2}

variable {J W η U : ℝ}

def Close (F : Frame) (w : Window) (m σ L a η : ℝ) :=
  ∀ z ∈ zone m L, ∀ v ∈ Icc (0:ℝ) (σ*L^2),
    |raw F w v σ z-raw F w 0 0 z| ≤ a*η*‖z‖^(-(4:ℝ))

def Origin (F : Frame) (w : Window) (m C : ℝ) :=
  ∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) 1 →
    |raw F w 0 0 z| ≤ C*‖z‖^(-(4:ℝ))

theorem Large.base (h : Large F w m σ H) (hh : 0 ≤ H)
    (hσ : σ ∈ Ioc (0:ℝ) 1) (hm : 0 ≤ m) (hz : 1 ≤ ‖z‖) :
    |raw F w 0 σ z| ≤ 2*H := by
  have hi := h (-z) (by rwa [norm_neg]) 0 (by constructor <;> linarith only [hm])
  rw [raw_eq,neg_zero,position,exp_zero,neg_smul,one_smul,mul_zero,neg_zero,exp_zero,one_mul]
  rw [zero_div,exp_zero,mul_one] at hi
  exact hi.trans ((mul_le_of_le_one_right (by have := hσ.1; positivity)
    (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Q_nonneg hσ.1.le _))
      (by norm_num))).trans (by linarith only [mul_le_mul_of_nonneg_left hσ.2 hh]))

theorem zone_bounds (h : Cut m σ L) (hz : z ∈ zone m L) :
    ‖z‖ ∈ Icc (exp (-(9/10*m))) L ∧ 1 ≤ L^4*‖z‖^(-(4:ℝ)) := by
  have hm := h.band.large
  have ha := (exp_pos _).trans_le hz.1
  refine ⟨⟨(exp_le_exp.mpr (by linarith only [hm])).trans hz.1,hz.2⟩,?_⟩
  rw [rpow_neg ha.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact pow_le_pow_left₀ ha.le hz.2 4

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
