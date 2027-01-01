module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Identify the endpoint slope of the entire moving integral and recover the required curvature price. -/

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

theorem adjacent (hT : 0 ≤ T) (hh : ∀ t ≥ T, level δ C J U k t) :
    Adjacent (delay F w m) T X (bill K (C+1+2*H)*a) := by
  intro t ht
  have hl := hh t ht.1
  refine ⟨coefficient F w m (disk δ t),?_⟩
  intro u hu
  have hu' := le_min_iff.mp hu.2
  have hs : exp (-u) ∈ Icc (exp (-X)) 1 :=
    ⟨exp_le_exp.mpr (neg_le_neg hu'.2),
      exp_le_one_iff.mpr (neg_nonpos.mpr (hT.trans (ht.1.trans hu.1)))⟩
  have hv : exp (-u) ∈ Icc (exp (-X)) (exp X) :=
    ⟨hs.1,hs.2.trans (one_le_exp h.radius.1)⟩
  have hm : 12*t ≤ m := by linarith only [h.large,ht.2,h.radius.2]
  have he := exp_le_exp.mpr (neg_le_neg hu.1)
  have hd := o.cut hl (h.band hv) he (by linarith only [ht.2,h.radius.2,h.large])
  have hc := h.control o hl hd hs he
  have ha := h.away o hl hd hs he (exp_le_exp.mpr (neg_le_neg hu'.1))
  have hi := hc.integral (h.joint _ (exp_pos _).le) (h.joint _ le_rfl) hs.2
    (zero_le_one.trans h.low) (h.entire _ hv).1 ha hm (o.fee hl.1)
  rw [slope,div_sub' (exp_pos _).ne',abs_div,abs_of_pos (exp_pos _),
    div_le_iff₀ (exp_pos _)]
  exact hi

theorem fit (hT : 0 ≤ T) (hh : ∀ t ≥ T, level δ C J U k t) (hx : T ≤ X) :
    Seam.Priced (price T (bill K (C+1+2*H)) (rough K H (exp (-T)))*a) X (delay F w m) :=
  linear (h.adjacent o hT hh)
    (bill_nonneg (zero_le_one.trans h.low)
      (by have hc := o.central; have hf := h.high; linarith only [hc,hf]))
    h.amount hT hx (rough_nonneg (zero_le_one.trans h.low) (zero_le_one.trans h.high) _)
    (fun _ hs => h.rough_bound hx hs)

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
