module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Bound the first-order error from the Jacobian and the crossing time by the same relative modulus. -/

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

theorem jacobian (hv : v ∈ Icc (0:ℝ) 1) :
    |exp (3*v)-1| ≤ 3*exp 3*v := by
  have ht := exp_le_exp.mpr (by linarith only [hv.2] : 3*v ≤ 3)
  have hi := mul_le_mul_of_nonneg_right (add_one_le_exp (-(3*v))) (exp_pos (3*v)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hi
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp (by linarith only [hv.1])))]
  linarith only [hi,mul_le_mul_of_nonneg_right ht hv.1]

def remainder (D : ℝ) := exp 3 + 3*exp 3*D + 3*D

theorem remainder_nonneg (hd : 0 ≤ B) : 0 ≤ remainder B := by unfold remainder; positivity

theorem first_order {f : ℝ → ℝ} (hf : Continuous f) (hr : 0 ≤ R)
    (hb : 0 ≤ B) (he : C ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hx : a ≤ C)
    (hu : u ∈ Icc 0 a) (hd : a-u ≤ 3*a^2)
    (h₀ : |b| ≤ B*R) (hv : ∀ v ∈ Icc 0 u, |f v-b| ≤ C*R) :
    |(∫ v in (0:ℝ)..u, exp (3*v)*f v) - a*b| ≤ remainder B*C*R*a := by
  have hp := he.1
  have hj (v : ℝ) (ht : v ∈ Icc 0 u) :
      |exp (3*v)*f v-b| ≤ (exp 3+3*exp 3*B)*C*R := by
    have hl := ht.2.trans (hu.2.trans hx)
    have hk := hl.trans he.2
    rw [show exp (3*v)*f v-b = exp (3*v)*(f v-b) + (exp (3*v)-1)*b by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos (exp_pos _),abs_mul]
    have h₁ := mul_le_mul (exp_le_exp.mpr (by linarith only [hk] : 3*v ≤ 3))
      (hv v ht) (abs_nonneg _) (exp_pos _).le
    have h₂ := mul_le_mul ((jacobian ⟨ht.1,hk⟩).trans
      (mul_le_mul_of_nonneg_left hl (by positivity))) h₀ (abs_nonneg _) (by positivity)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hm := duration_bound hu.1 hj
  have hf' : Continuous (fun v => exp (3*v)*f v) := by fun_prop
  rw [intervalIntegral.integral_sub (hf'.intervalIntegrable ..)
    intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at hm
  have hn : |u*b-a*b| ≤ 3*C*R*a*B := by
    rw [← sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hu.2),neg_sub]
    have hi : a-u ≤ 3*C*a := hd.trans
      (by linarith only [mul_le_mul_of_nonneg_right hx ha])
    exact (mul_le_mul hi h₀ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact (abs_sub_le _ (u*b) _).trans ((add_le_add (hm.trans
    (mul_le_mul_of_nonneg_left hu.2 (by positivity))) hn).trans_eq (by unfold remainder; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
