module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose the radial growth before selecting the finite polynomial order of the shell estimate. -/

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

def disk (δ t : ℝ) := exp (δ*t)
def rate (t : ℝ) := exp (-(7/8*t))

structure Order (δ β C J : ℝ) (p : ℕ) : Prop where
  pos : 0 < δ
  tiny : δ ≤ 1/128
  inside : δ*β ≤ 1/128
  shell : J+5 ≤ δ*p
  central : 1 ≤ C
  outer : 1 ≤ J

theorem order {β : ℝ} (hβ : 1 ≤ β) (hc : 1 ≤ C) :
    Order (1/(128*β)) β C 100 (shellOrder β) := by
  have hp : 0 < β := zero_lt_one.trans_le hβ
  let δ := 1/(128*β)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨hd,?_,?_,?_,hc,by norm_num⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hβ])
  · exact le_of_eq (by field_simp)
  change 100+5 ≤ δ*(shellOrder β:ℝ)
  rw [mul_comm δ,← div_le_iff₀ hd,show (100:ℝ)+5 = 105 by norm_num]
  exact Nat.le_ceil _

def level (δ C J K : ℝ) (p : ℕ) (t : ℝ) :=
  0 ≤ t ∧ 4 ≤ disk δ t ∧ C ≤ exp (t/32) ∧ K ≤ exp (t/32) ∧
    K*4^p*exp J ≤ exp t

variable {β δ : ℝ} {k : ℕ}

theorem Order.eventual (o : Order δ β C J k) (K : ℝ) :
    ∀ᶠ t in atTop, level δ C J K k t := by
  have ht := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have hd := tendsto_exp_atTop.comp (ht.const_mul_atTop o.pos)
  have hu := tendsto_exp_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ) < 32))
  exact (eventually_ge_atTop _).and ((hd.eventually_ge_atTop _).and
    ((hu.eventually_ge_atTop _).and ((hu.eventually_ge_atTop _).and
      (tendsto_exp_atTop.eventually_ge_atTop _))))

theorem Order.fee (o : Order δ β C J k) (ht : 0 ≤ t) :
    rate t * (disk δ t)^6 ≤ fade t := by
  rw [rate,disk,fade,← exp_natCast_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_right o.tiny ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
