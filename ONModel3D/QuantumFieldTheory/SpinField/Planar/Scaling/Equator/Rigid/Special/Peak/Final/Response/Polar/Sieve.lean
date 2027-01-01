module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Symmetry
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Inclusion-exclusion over omitted directions keeps exactly the terms
in which every direction is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

open scoped Classical

variable (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (v : Fin n → E)


def avoid (r : Fin n → Fin n) (j : Fin n) : ℝ :=
  if ∀ i, r i ≠ j then 1 else 0

theorem full (r : Fin n → Fin n) :
    (∏ j, (1 - avoid r j)) = if Function.Surjective r then (1:ℝ) else 0 := by
  split
  · rename_i hr
    refine prod_eq_one fun j _ => ?_
    obtain ⟨i,hi⟩ := hr j
    simp [avoid,show ¬ ∀ k, r k ≠ j from fun h => h i hi]
  rename_i hr
  unfold Function.Surjective at hr
  push Not at hr
  obtain ⟨j,hj⟩ := hr
  exact prod_eq_zero (mem_univ j) (by simp [avoid,hj])

def drop (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then 0 else v i

theorem factor (s : Finset (Fin n)) (r : Fin n → Fin n) :
    T (drop v s ∘ r) = (∏ j ∈ s, avoid r j) * T (v ∘ r) := by
  by_cases hr : ∀ i, r i ∉ s
  · rw [prod_eq_one (f := avoid r) (s := s) (fun j hj => by
      rw [avoid,ite_eq_left]
      exact fun i hi => hr i (hi.symm ▸ hj)),one_mul]
    exact congrArg T (funext fun i => by simp [drop,hr i])
  push Not at hr
  obtain ⟨i,hi⟩ := hr
  rw [T.map_coord_zero i (by simp [drop,hi]),prod_eq_zero hi (show avoid r (r i) = 0 from
    ite_eq_right (fun he => he i rfl)),zero_mul]

theorem sieve (r : Fin n → Fin n) :
    (∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1:ℝ)^s.card * T (drop v s ∘ r)) =
      if Function.Surjective r then T (v ∘ r) else 0 := by
  have h := congrArg (· * T (v ∘ r)) (prod_sub (fun _ => (1:ℝ)) (avoid r) univ)
  rw [full,sum_mul] at h
  simpa only [ite_mul,one_mul,zero_mul,prod_const_one,mul_one,mul_assoc,factor] using h.symm

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
