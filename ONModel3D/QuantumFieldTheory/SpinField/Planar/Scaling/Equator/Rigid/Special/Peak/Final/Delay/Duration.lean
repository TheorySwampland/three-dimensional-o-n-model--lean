module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Clock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Evaluate the change of delay to first order at a fixed physical mark. -/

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

theorem crossing_iff (ha : 0 ≤ a) (hu : pull a u = u) (v : ℝ) :
    v ≤ pull a v ↔ v ≤ u := by
  have hi := pull_anti ha
  constructor
  · intro hv
    by_contra! he
    exact he.not_ge (hv.trans ((hi he.le).trans_eq hu))
  exact fun h => h.trans (hu.symm.le.trans (hi h))

theorem duration (ha : 0 ≤ a) (ht : u ∈ Icc 0 a) (hu : pull a u = u) :
    a-u ≤ 3*a^2 := by
  have hi := exp_le_one_iff.mpr (show -(2*u) ≤ 0 by linarith only [ht.1])
  have hh := Source.logRemainder_quadratic (show 0 ≤ a*exp (-(2*u)) by positivity)
  rw [Source.logRemainder,← pull,hu] at hh
  have hp := mul_le_of_le_one_right ha hi
  have hv := pow_le_pow_left₀ (by positivity) hp 2
  have hj := mul_le_mul_of_nonneg_left (add_one_le_exp (-(2*u))) ha
  linarith only [hh,hv,hj,mul_le_mul_of_nonneg_left ht.2 ha]

theorem clock_small (hσ : 0 < σ) (hL : σ*L^2 ≤ 1) (hz : ‖z‖ ≤ L)
    (hv : v ∈ Ioc 0 (log (D σ (position (-v) z)))) :
    v ≤ σ*‖z‖^2 ∧ v ≤ 1 := by
  have hi := hv.2
  rw [← pull_eq] at hi
  have hj := (hi.trans (pull_bounds (Q_nonneg hσ.le z) hv.1.le).2).trans
    (mul_le_mul_of_nonneg_left (quadratic_norm z) hσ.le)
  exact ⟨hj,hj.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz 2) hσ.le).trans hL)⟩

theorem raw_eq (F : Frame) (w : Window) (v σ : ℝ) (z : Point 2) :
    raw F w v σ z = exp (-(6*v))*Seam.k F w v σ (position (-v) z) := by
  change _ = exp (-(6*v))*(exp (6*v)*raw F w v σ (position v (position (-v) z)))
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  exact congrArg (raw F w v σ) (by simpa using (position_inv (-v) z).symm)

theorem Joint.raw_continuous (h : Joint F w σ) :
    Continuous (fun p : ℝ × Point 2 => raw F w p.1 σ p.2) := by
  simp only [raw_eq]
  exact Continuous.mul (by fun_prop) (Continuous.comp h (continuous_fst.prodMk
    (show Continuous (fun p : ℝ × Point 2 => position (-p.1) p.2) by
      unfold position; fun_prop)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
