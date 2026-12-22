module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Sampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Large balls are contained in an enlarged child. There are (3L)³
such children of side one L-th of the parent side. The extra factor
27 in their number is independent of the subdivision parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {A : Finset Site} {m l L : ℕ} {f : Site → ℝ} {o : Site}

def corner (o : Site) (l : ℕ) (i : Fin 3 → Fin L) : Site :=
  fun j => child o l i j - l

def window (A : Finset Site) (o : Site) (l : ℕ) (i : Fin 3 → Fin L) : Finset Site :=
  A ∩ cube (corner o l i) (3*l)

private theorem mem_window {x y : Site} {i : Fin 3 → Fin L}
    (hx : x ∈ cube (child o l i) l) (hy : y ∈ A) (hd : dist y x < l) :
    y ∈ window A o l i := by
  refine Finset.mem_inter.mpr ⟨hy, mem_cube.mpr fun a => ?_⟩
  have ha := mem_cube.mp hx a
  have h := (dist_le_pi_dist y x a).trans_lt hd
  rw [Int.dist_eq, abs_lt] at h
  have h' : -(l : ℤ) < y a - x a ∧ y a - x a < l := by exact_mod_cast h
  unfold corner
  omega

private theorem ballMass_le (hf : ∀ x ∈ A, 0 ≤ f x) (hl : 1 ≤ l)
    (hA : A ⊆ cube o (3 * (L*l))) {x : Site} (hx : x ∈ A) :
    ∃ i : Fin 3 → Fin (3*L), ballMass A l f x ≤ ∑ y ∈ window A o l i, f y := by
  rw [← Nat.mul_assoc] at hA
  obtain ⟨i,hi⟩ := exists_child hl (hA hx)
  rw [ballMass, ← Finset.sum_filter]
  exact ⟨i, Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hy => mem_window hi (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2)
    (fun y hy _ => hf y (Finset.mem_inter.mp hy).1)⟩

/-- Either most of the mass can be sampled at mutual distance at least
l, or one enlarged child carries at least a fraction 1/(2m) of the mass. -/
theorem grid_step (hf : ∀ x ∈ A, 0 ≤ f x) (hl : 1 ≤ l)
    (hA : A ⊆ cube o (3 * (L*l))) (m : ℕ) :
    (∑ x ∈ A, f x) ^ m ≤
      (2 * (m : ℝ)) ^ m * ∑ i : Fin 3 → Fin (3*L), (∑ x ∈ window A o l i, f x) ^ m
      + 2 ^ m * tuples A m l f := by
  have hw (i : Fin 3 → Fin (3*L)) : 0 ≤ ∑ x ∈ window A o l i, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_inter.mp hx).1
  by_cases h : ∀ x ∈ A, (m : ℝ) * ballMass A l f x ≤ (∑ y ∈ A, f y) / 2
  · exact (many_tuples hf h).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => pow_nonneg (hw i) _)))
  push Not at h
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨i,hi⟩ := ballMass_le hf hl hA hx
  have ht : (∑ y ∈ A, f y) ≤ 2 * m * ∑ y ∈ window A o l i, f y := by
    linarith only [h, mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) m)]
  have hh := pow_le_pow_left₀ (Finset.sum_nonneg hf) ht m
  rw [mul_pow] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (s := Finset.univ) (f := fun j => (∑ y ∈ window A o l j, f y)^m)
      (fun j _ => pow_nonneg (hw j) _) (Finset.mem_univ i)) (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (tuples_nonneg hf m l))))

/-- A bounded number of pieces can be combined without normalizing their masses. -/
theorem finite_power {ι : Type*} {s : Finset ι} {g : ι → ℝ}
    (hg : ∀ x ∈ s, 0 ≤ g x) (hm : 0 < m) :
    (∑ x ∈ s, g x)^m ≤ (s.card : ℝ)^m * ∑ x ∈ s, (g x)^m := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp only [h, Finset.sum_empty, zero_pow hm.ne', mul_zero, le_refl]
  obtain ⟨x,hx,hg'⟩ := Finset.exists_max_image s g h
  have hh := Finset.sum_le_sum hg'
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  refine (pow_le_pow_left₀ (Finset.sum_nonneg hg) hh m).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun y => g y ^ m) (fun y hy => pow_nonneg (hg y hy) m) hx)
    (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
