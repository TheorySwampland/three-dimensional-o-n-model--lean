module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pay the time displacement and the moving magnetic unit by a quarter power of the quadratic length. -/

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

def Large (F : Frame) (w : Window) (n σ C : ℝ) :=
  ∀ x : Point 2, 1 ≤ ‖x‖ → ∀ v ∈ Icc (0:ℝ) (4*n),
    |Seam.k F w v σ x| ≤ C*(1+σ)*exp (v/32)*(D σ x)^(-(9/4:ℝ))

theorem slow (h : 1 ≤ a) (hv : v ∈ Icc (0:ℝ) (log a)) :
    exp (v/32) ≤ a^(1/8:ℝ) := by
  have ha := zero_lt_one.trans_le h
  rw [Real.rpow_def_of_pos ha,exp_le_exp]
  linarith only [hv.1,hv.2]

theorem Large.long (h : Large F w n σ C) (hc : 0 ≤ C) (hσ : 0 < σ)
    (hx : 1 ≤ ‖x‖) (ht : log (D σ x) ≤ 4*n) :
    |piece F w 0 σ x| ≤ 8*C*(1+σ)*(D σ x)^(-(2:ℝ)) := by
  have hd := D_pos hσ.le x
  have ha := period hσ.le x
  have hv := Real.log_le_rpow_div hd.le (by norm_num : (0:ℝ) < 1/8)
  have hp (v : ℝ) (he : v ∈ Icc (0:ℝ) (log (D σ x))) :
      |Seam.k F w v σ x| ≤ C*(1+σ)*(D σ x)^(1/8:ℝ)*(D σ x)^(-(9/4:ℝ)) := by
    refine (h x hx v ⟨he.1,he.2.trans ht⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (slow (le_add_of_nonneg_right (Q_nonneg hσ.le _)) he) (by positivity)) (by positivity))
  unfold piece
  simp only [add_zero]
  refine (duration_bound ha.1 hp).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_)
  simp only [Real.rpow_def_of_pos hd]
  rw [show log (D σ x)*(-(2:ℝ)) =
      log (D σ x)*(1/8)+log (D σ x)*(-(9/4))+log (D σ x)*(1/8) by ring,
    exp_add,exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
