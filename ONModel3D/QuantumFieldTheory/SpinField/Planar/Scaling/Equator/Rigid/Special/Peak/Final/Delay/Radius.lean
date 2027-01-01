module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use a single disk for the full neighboring logarithmic interval. -/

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

namespace Order
variable (o : Order δ β C J k)
include o

theorem mild (ht : 0 ≤ t) (hs : σ ≤ exp (-t)) :
    σ*(disk δ t)^2 ≤ rate t := by
  refine (mul_le_mul_of_nonneg_right hs (sq_nonneg _)).trans ?_
  rw [rate,disk,← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_right o.tiny ht]

theorem usable (hk : 1 ≤ K) (h : level δ C J K k t) (hp : 0 < σ) (hs : σ ≤ exp (-t)) :
    σ*(disk δ t)^2 ≤ 1/C ∧ σ*(disk δ t/4)^2 ≤ 1/K := by
  have ht := h.1
  have hu : rate t * exp (t/32) ≤ 1 := by
    rw [rate,← exp_add,exp_le_one_iff]
    linarith only [ht]
  have hl := o.mild ht hs
  have hd : 0 ≤ disk δ t := (exp_pos _).le
  rw [le_div_iff₀ (zero_lt_one.trans_le o.central),
    le_div_iff₀ (zero_lt_one.trans_le hk)]
  exact ⟨(mul_le_mul hl h.2.2.1 (zero_le_one.trans o.central) (exp_pos _).le).trans hu,
    (mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [hd] : disk δ t /4 ≤ disk δ t) 2) hp.le).trans hl)
      h.2.2.2.1 (zero_le_one.trans hk) (exp_pos _).le).trans hu⟩

theorem cut (h : level δ C J K k t) (hb : Band m m σ) (hs : σ ≤ exp (-t))
    (hm : t ≤ m) : Cut m σ (disk δ t) := by
  have ht := h.1
  exact ⟨hb,(by norm_num : (2:ℝ) ≤ 4).trans h.2.1,
    exp_le_exp.mpr (by linarith only [hm,ht,mul_le_mul_of_nonneg_right o.tiny ht]),
    (o.mild ht hs).trans (exp_le_one_iff.mpr (by linarith only [ht]))⟩

theorem near (h : level δ C J K k t) (hp : 0 < σ) (hs : σ ≤ exp (-t)) :
    C*σ^(15/16:ℝ)*(disk δ t)^β ≤ rate t := by
  have ht := h.1
  have hc := zero_le_one.trans o.central
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul h.2.2.1 (rpow_le_rpow hp.le hs (by norm_num : (0:ℝ) ≤ 15/16))
      (by positivity) (exp_pos _).le) (by unfold disk; positivity : 0 ≤ (disk δ t)^β)).trans ?_
  rw [rate,disk,← exp_mul,← exp_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [ht,mul_le_mul_of_nonneg_right o.inside ht]

end Order

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
