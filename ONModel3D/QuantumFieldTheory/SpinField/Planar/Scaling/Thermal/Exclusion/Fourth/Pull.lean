module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Derivative
import Mathlib.Tactic.Ring

/-! Local pairing of a distinguished angular leg. The denominator
counts incident slots, with repeated endpoints counted separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

variable {V : Type} [DecidableEq V]

def Pull (m : Bool) (c : Fin 2) (x : V) (F : Obs V) (n : ℕ) (H : Obs V) : Prop :=
  ∃ G, Derives x F G ∧ turn m c x * G + (n : Obs V) * (leg m c x * F) = H

namespace Pull

variable {m : Bool} {c : Fin 2} {x : V} {F H F' H' : Obs V} {n n' : ℕ}

theorem mul (h : Pull m c x F n H) (h' : Pull m c x F' n' H') :
    Pull m c x (F * F') (n + n') (H * F' + H' * F) := by
  obtain ⟨G, hg, rfl⟩ := h
  obtain ⟨G', hg', rfl⟩ := h'
  refine ⟨_, hg.mul hg', ?_⟩
  rw [Nat.cast_add]
  ring

theorem smul (h : Pull m c x F n H) (u : ℝ) :
    Pull m c x (u • F) n (u • H) := by
  obtain ⟨G, hg, rfl⟩ := h
  refine ⟨_, hg.smul u, ?_⟩
  simp only [mul_smul_comm, smul_add]

theorem contract_mean [Fintype V] (h : Pull m c x F n H) :
    (1 + (n : ℝ)) * mean (leg m c x * F) = mean H := by
  obtain ⟨G, hg, rfl⟩ := h
  have hz := ((Derives.turn m c x).mul hg).zero
  rw [neg_mul, map_add, map_neg, neg_add_eq_zero] at hz
  rw [map_add, ← hz, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, add_mul, one_mul]

theorem prod {I : Type} [DecidableEq I] (s : Finset I)
    {f g : I → Obs V} {k : I → ℕ} (h : ∀ i, Pull m c x (f i) (k i) (g i)) :
    Pull m c x (∏ i ∈ s, f i) (∑ i ∈ s, k i)
      (∑ i ∈ s, g i * ∏ j ∈ s.erase i, f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨0, Derives.one _, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      Finset.erase_insert hi]
    have he := (h i).mul ih
    rw [Finset.sum_mul] at he
    have hd : (∑ j ∈ s, g j * ∏ l ∈ (insert i s).erase j, f l) =
        ∑ j ∈ s, (g j * ∏ l ∈ s.erase j, f l) * f i := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
        Finset.prod_insert (fun hh => hi (Finset.mem_of_mem_erase hh))]
      ring
    rwa [hd]

theorem atom (m : Bool) (c d : Fin 2) (x y : V) :
    Pull m c x (leg m d y) (if y = x then 1 else 0)
      (if y = x ∧ d = dual m c then size m • (1 : Obs V) else 0) := by
  refine ⟨_, Derives.leg _ _ _ _, ?_⟩
  by_cases hy : y = x
  · subst y
    simp only [ite_true, Nat.cast_one, one_mul, true_and]
    ext z : 1
    rw [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply]
    change tangent m c (z x) * tangent m d (z x) + form m c (z x) * form m d (z x) = _
    rw [contract]
    split <;> simp [Complex.real_smul]
  · simp [hy]

theorem tail (m : Bool) (c : Fin 2) (x y : V) :
    Pull m c x (weight m • leg m (dual m c) y) (if y = x then 1 else 0)
      (if y = x then 1 else 0) := by
  have h := (atom m c (dual m c) x y).smul (weight m)
  simpa only [and_true, smul_ite, smul_zero, smul_smul, weight_size, one_smul] using h

def orderAt (x y z : V) : ℕ :=
  (if y = x then 1 else 0) + (if z = x then 1 else 0)

def emit (m : Bool) (c d : Fin 2) (x y z : V) : Obs V :=
  (if y = x ∧ d = dual m c then leg m c z else 0) +
  (if z = x ∧ d = c then leg m c y else 0)

theorem link (m : Bool) (c d : Fin 2) (x y z : V) :
    Pull m c x (pair m d y z) (orderAt x y z) (emit m c d x y z) := by
  have h := ((atom m c d x y).mul (atom m c (dual m d) x z)).smul (weight m)
  unfold pair orderAt emit
  convert h using 1
  rw [smul_add]
  congr 1
  · split
    · rename_i ht
      rw [ht.2, dual_dual, smul_mul_assoc, one_mul, smul_smul, weight_size, one_smul]
    · rw [zero_mul, smul_zero]
  · simp only [show (dual m d = dual m c) ↔ d = c from
      ⟨fun h => by simpa using congrArg (dual m) h, congrArg _⟩]
    split
    · rename_i ht
      rw [ht.2, smul_mul_assoc, one_mul, smul_smul, weight_size, one_smul]
    · rw [zero_mul, smul_zero]

end Pull

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
