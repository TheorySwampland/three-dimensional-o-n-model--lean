module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Derivative
import Mathlib.Tactic

/-! One-variable derivatives of a radius and of a component of the unit
vector. A coordinate update moves exactly one radius in the first plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Function
open Leaf (Side)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type}

theorem derivative_norm {f : ℝ → ℂ} {s : ℝ} {d : Fin 2 → ℝ}
    (hp : 0 < ‖f s‖) (h : ∀ l, HasDerivAt (fun y => part (f y) l) (d l) s) :
    let e := f s / (‖f s‖ : ℂ)
    HasDerivAt (fun y => ‖f y‖) (part e 0 * d 0 + part e 1 * d 1) s := by
  let g (z : ℂ) := part z 0 * part z 0 + part z 1 * part z 1
  have he (z : ℂ) : ‖z‖ = Real.sqrt (g z) := Complex.norm_def _
  have hg : 0 < g (f s) := Real.sqrt_pos.mp ((he (f s)) ▸ hp)
  have ht := ((h 0).mul (h 0)).add ((h 1).mul (h 1))
  refine ((ht.sqrt hg.ne').congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => he (f y))
  change _ / (2 * Real.sqrt (g (f s))) = _
  rw [part_div, part_div, ← he]
  field_simp
  ring

variable (G : Graph N V E) (q : Base N V E) {s : ℝ} {x : Space E} {i : Side E}

def speed (s : ℝ) (x : Space E) (i : Side E) :=
  (conj (unit G q s x i) * G.drift q (i,true)).re

theorem time_radius (hp : 0 < G.T q s x true i) :
    HasDerivAt (fun r => G.T q r x true i) (speed G q s x i) s := by
  have h (l : Fin 2) : HasDerivAt (fun r : ℝ => part (G.Z q r x (i,true)) l)
      (part (G.drift q (i,true)) l) s := by
    simp_rw [part_Z]
    simpa only [one_mul] using ((((hasDerivAt_id' s).mul_const
      (part (G.drift q (i,true)) l)).const_add (part 1 l)).add_const (x ((i,true),l)))
  refine (derivative_norm (f := fun r => G.Z q r x (i,true)) hp h).congr_deriv ?_
  simp [speed, unit, Graph.T, part]
  ring

variable [DecidableEq E]

abbrev axis (i : Side E) (l : Fin 2) : Index E := ((i,true),l)

theorem update_Z (s : ℝ) (x : Space E) (i : Side E) (l k : Fin 2) :
    HasDerivAt (fun r => part (G.Z q s (update x (axis i l) r) (i,true)) k)
      (if k = l then 1 else 0) (x (axis i l)) := by
  simp_rw [part_Z]
  by_cases he : k = l
  · subst k
    simp only [axis, update_self, ↓reduceIte]
    exact (hasDerivAt_id' _).const_add _
  simp only [axis, update_of_ne (show ((i,true),k) ≠ ((i,true),l) by simp [he]), ite_eq_right he]
  exact hasDerivAt_const _ _

theorem update_radius (hp : 0 < G.T q s x true i) (l : Fin 2) :
    HasDerivAt (fun r => G.T q s (update x (axis i l) r) true i)
      (part (unit G q s x i) l) (x (axis i l)) := by
  have h : 0 < ‖G.Z q s (update x (axis i l) (x (axis i l))) (i,true)‖ := by
    rw [update_eq_self]
    exact hp
  refine (derivative_norm (f := fun r => G.Z q s (update x (axis i l) r) (i,true))
    h (update_Z G q s x i l)).congr_deriv ?_
  fin_cases l <;> simp [unit, Graph.T]

theorem update_unit (hp : 0 < G.T q s x true i) (l : Fin 2) :
    HasDerivAt (fun r => part (unit G q s (update x (axis i l) r) i) l)
      ((1 - part (unit G q s x i) l ^ 2) / G.T q s x true i) (x (axis i l)) := by
  simp_rw [unit, part_div]
  have he := update_Z G q s x i l l
  rw [ite_eq_left rfl] at he
  refine (he.div (update_radius G q hp l) (by rw [update_eq_self]; exact hp.ne')).congr_deriv ?_
  rw [update_eq_self, unit, part_div]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
