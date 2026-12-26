module

public import ONModel3D.StatisticalMechanics.Cylinder.Singlet.Reflection
import Mathlib.Tactic

/-! The inner product on the transverse coordinates, as an invariant two-slot tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet

open Finset MeasureTheory Filter
open scoped Topology Matrix

variable {N L : ℕ+} {β ρ lead : ℝ} {p : Option Momentum} {a : Occupation}

variable {J : Type} [Fintype J]

/-- The sum of pure coordinate tensors with the fixed longitudinal axis removed. -/
def metric (N : ℕ+) (J : Type) [Fintype J] : Tensor N J :=
  (∑ k : Fin N, Pi.single (fun _ => k) (1 : ℂ)) - Pi.single (fun _ => 0) 1

theorem metric_apply (i : J → Fin N) :
    metric N J i = (∑ k : Fin N, if i = fun _ => k then 1 else 0) -
      (if i = fun _ => 0 then 1 else 0) := by
  rw [metric, Pi.sub_apply, Finset.sum_apply i]
  simp only [Pi.single_apply]

theorem metric_value (t : J) (i : J → Fin N) :
    metric N J i = (if i = fun _ => i t then 1 else 0) -
      (if i = fun _ => 0 then 1 else 0) := by
  rw [metric_apply, sum_eq_single_of_mem (i t) (mem_univ _)]
  intro k _ hk
  exact ite_eq_right (fun h => hk (congrFun h t).symm)

theorem metric_diag (t : J) {k : Fin N} (hk : k ≠ 0) :
    metric N J (fun _ => k) = 1 := by
  have h : (fun _ : J => k) ≠ fun _ => 0 := fun e => hk (congrFun e t)
  rw [metric_value t, ite_eq_left rfl, ite_eq_right h, sub_zero]

theorem metric_polarization (N : ℕ+) (a : Occupation) :
    IsPolarization a (metric N (Slot a)) := by
  constructor
  · rintro i ⟨t, ht⟩
    rw [metric_value t, ht, sub_self]
  · intro π _ i
    have h (k : Fin N) : i ∘ π = (fun _ => k) ↔ i = (fun _ => k) :=
      π.surjective.injective_comp_right.eq_iff (a := i) (b := fun _ => k)
    simp only [metric_apply, h]

omit [Fintype J] in
theorem two_cases (e : Fin 2 ≃ J) (r : J) : r = e 0 ∨ r = e 1 := by
  obtain ⟨k, rfl⟩ := e.surjective r
  fin_cases k <;> simp

omit [Fintype J] in
theorem two_const (e : Fin 2 ≃ J) (i : J → Fin N) (k : Fin N) :
    i = (fun _ => k) ↔ i (e 0) = k ∧ i (e 1) = k := by
  refine ⟨fun h => ⟨congrFun h _, congrFun h _⟩, ?_⟩
  rintro ⟨h₀, h₁⟩
  funext r
  rcases two_cases e r with rfl | rfl
  · exact h₀
  · exact h₁

theorem metric_two (e : Fin 2 ≃ J) (i : J → Fin N) :
    metric N J i = (if i (e 0) = i (e 1) then 1 else 0) -
      (if i (e 0) = 0 then 1 else 0) * (if i (e 1) = 0 then 1 else 0) := by
  rw [metric_value (e 1)]
  by_cases h₀ : i (e 0) = 0 <;> by_cases h₁ : i (e 1) = 0 <;> simp [two_const e, h₀, h₁]

theorem metric_fixed [DecidableEq J] (N : ℕ+) (e : Fin 2 ≃ J) : Fixed (metric N J) := by
  intro g
  funext i
  have h (k : Fin N) : Degree.entry g.val i (fun _ => k) =
      (g.val.val (i (e 0)) k : ℂ) * g.val.val (i (e 1)) k := by
    unfold Degree.entry
    rw [← e.prod_comp, Fin.prod_univ_two]
  rw [metric_two e, ← Degree.representation_apply]
  unfold metric
  rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply i]
  simp only [Degree.representation_apply,
    Degree.rotate_single, mul_one, h, Degree.rows, Restriction.col_zero,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Singlet
end
