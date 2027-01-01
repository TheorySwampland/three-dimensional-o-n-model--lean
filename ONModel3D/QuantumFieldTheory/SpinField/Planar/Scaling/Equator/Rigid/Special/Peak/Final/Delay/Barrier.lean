module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absorb the fixed curvature loss by the chosen power of the separating shell. -/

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

variable {β δ : ℝ} {k : ℕ}

theorem Order.away (o : Order δ β C J k) (h : level δ C J K k t) (hk : 0 ≤ K)
    (hs : exp (-(t+1)) ≤ σ) :
    K*(disk δ t/4)^(-(k:ℝ))*σ^(-J) ≤ σ*fade t := by
  have ht := h.1
  have hj := zero_le_one.trans o.outer
  have hd : 0 < disk δ t := exp_pos _
  have hp := (exp_pos _).trans_le hs
  have hi := rpow_le_rpow_of_nonpos (exp_pos _) hs (neg_nonpos.mpr hj)
  have hh : K*(disk δ t/4)^(-(k:ℝ)) * exp (-(t+1))^(-J) =
      K*4^k*exp J * exp (-(δ*t)*k+t*J) := by
    rw [rpow_neg (by positivity : 0 ≤ disk δ t / 4),rpow_natCast,div_pow,inv_div,disk,
      ← exp_natCast_mul,← exp_mul,div_eq_mul_inv,← exp_neg,← mul_assoc K,
      mul_assoc (K*4^k),mul_assoc (K*4^k),← exp_add,← exp_add]
    ring_nf
  refine (mul_le_mul_of_nonneg_left hi (by positivity :
    0 ≤ K*(disk δ t/4)^(-(k:ℝ)))).trans ?_
  rw [hh]
  apply le_trans (mul_le_mul_of_nonneg_right h.2.2.2.2 (exp_pos _).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (fade_pos _).le)
  rw [fade,← exp_add,← exp_add,exp_le_exp]
  have he := mul_le_mul_of_nonneg_right o.shell ht
  have hu := h.2.1
  have hm : 1 ≤ t := by
    by_contra! ha
    have hh : disk δ t ≤ exp 1 := exp_le_exp.mpr
      (by linarith only [ha,ht,mul_le_mul_of_nonneg_right o.tiny ht])
    linarith only [hh,hu,exp_one_lt_three]
  linarith only [he,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
