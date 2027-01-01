module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Input
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Use exactly the same central disk at all curvatures in the neighboring interval. -/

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

variable {T X : ℝ}

namespace Input
variable (h : Input F w m X a β C J K H U k) (o : Order δ β C J k)
include h o

theorem control (ht : level δ C J U k t)
    (hd : Cut m σ (disk δ t)) (hi : σ ∈ Icc (exp (-X)) 1)
    (he : σ ≤ exp (-t)) :
    Control F w m σ (disk δ t) a (rate t) (C+1+2*H) := by
  have hp := hd.band.pos
  have hh : σ ∈ Icc (exp (-X)) (exp X) := ⟨hi.1,hi.2.trans (one_le_exp h.radius.1)⟩
  have hm : disk δ t ∈ Icc 1 (exp (m/4)) :=
    ⟨by linarith only [hd.large],hd.small.trans
      (exp_le_exp.mpr (by linarith only [h.large]))⟩
  have hn := h.variablePoint σ hi _ hm (o.usable h.fixed ht hp he).1
  refine Delay.control hd h.amount (zero_le_one.trans o.central) (zero_le_one.trans h.high)
    ⟨o.mild ht.1 he,exp_le_one_iff.mpr (by linarith only [ht.1])⟩ hi.2 h.origin ?_
    (h.entire σ hh).2
  intro z hz v hv
  refine (hn v hv z (zone_bounds hd hz).1).trans ?_
  have ht' := mul_le_mul_of_nonneg_left (o.near ht hp he) h.amount
  exact mul_le_mul_of_nonneg_right ((le_of_eq (by ring)).trans ht') (by positivity)

theorem away (ht : level δ C J U k t)
    (hd : Cut m σ (disk δ t)) (hi : σ ∈ Icc (exp (-X)) 1)
    (he : σ ≤ exp (-t)) (hs : exp (-(t+1)) ≤ σ) :
    Away F w m σ (disk δ t) (a*σ*fade t) := by
  intro y hy v hv
  have hm : disk δ t /4 ∈ Icc 1 (exp (m/4)) :=
    ⟨by linarith only [ht.2.1],(div_le_self (by linarith only [hd.large]) (by norm_num)).trans
      (hd.small.trans (exp_le_exp.mpr (by linarith only [h.large])))⟩
  refine (h.separated σ hi _ hm (o.usable h.fixed ht hd.band.pos he).2 y hy v hv).trans ?_
  have ht' := mul_le_mul_of_nonneg_left (o.away ht (zero_le_one.trans h.fixed) hs) h.amount
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith only [ht']

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
