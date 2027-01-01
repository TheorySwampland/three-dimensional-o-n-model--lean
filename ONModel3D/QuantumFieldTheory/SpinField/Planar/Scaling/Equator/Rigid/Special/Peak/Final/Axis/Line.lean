module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Second
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Apply the scalar ramp identity to any parametrized coordinate slice of the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set Filter Metric
open scoped Topology

variable {μ : Measure (Point 2)} {D : Fin 7 → Point 2 → Point 2 → ℝ}
    {K : Point 2 → Point 2 → ℝ} {x w z : Point 2} {A : ℝ}

variable {i : Fin 3} {P : ℝ → Point 2} {n m : Fin 6}

structure Slice (P : ℝ → Point 2) (i : Fin 3) : Prop where
  continuous : Continuous P
  axis : ∀ a, P a i = a
  add : ∀ a t, line (P a) i (t-a) = P t

theorem Slice.deriv (s : Slice P i) (h : Response μ D) (hn : direction n = i)
    (a : ℝ) (w : Point 2) :
    HasDerivAt (fun t => D n.castSucc (P t) w) (D n.succ (P a) w) a := by
  have ht := h.step n (P a) w
  rw [hn] at ht
  have hh := HasDerivAt.comp_sub_const (f := fun t => D n.castSucc (line (P a) i t) w) a a
    (show HasDerivAt _ (D n.succ (P a) w) (a-a) by rwa [sub_self])
  simp only [s.add] at hh
  exact hh

theorem Slice.integrate (s : Slice P i) (h : Response μ D)
    (hn : direction n = i) (hm : direction m = i) (he : m.castSucc = n.succ)
    (a : ℝ) (w : Point 2) :
    (∫ t, max (a-t) 0 * D m.succ (P t) w) = D n.castSucc (P a) w := by
  have hd := s.deriv h hm
  rw [he] at hd
  refine second (g := fun t => D n.succ (P t) w) a (fun t => s.deriv h hn t w)
    (fun t => hd t w) ((h.continuous _ w).comp s.continuous) ?_
  intro t ht
  have hp : 1 < ‖P t‖ := ht.trans_le (by
    have hv := norm_le_pi_norm (P t) i
    rwa [s.axis,Real.norm_eq_abs] at hv)
  exact ⟨h.support _ _ _ hp,h.support _ _ _ hp,h.support _ _ _ hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end
