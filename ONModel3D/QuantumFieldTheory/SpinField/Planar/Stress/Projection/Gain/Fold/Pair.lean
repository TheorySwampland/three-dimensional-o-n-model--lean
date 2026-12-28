module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Mirror

/-!
# Domination by a pair of uniform windows of opposite colors
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {l a b : ℕ}

/-- Multiplicities of the two magnetic colors. -/
def count (i : Fin m → Fin 2) (j : Fin 2) := (Finset.univ.filter (fun k => i k = j)).card

theorem count_le (i : Fin m → Fin 2) (j : Fin 2) : count i j ≤ m := by
  simpa [count] using
    Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun k => i k = j)

theorem prod_colors {R : Type*} [CommMonoid R] (i : Fin m → Fin 2) (f : Fin 2 → R) :
    (∏ k, f (i k)) = (f 0) ^ count i 0 * (f 1) ^ count i 1 := by
  have ht (k : Fin m) : (¬ i k = 0) ↔ i k = 1 := by omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => i k = 0)]
  simp only [ht]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [count, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ h => congrArg f (Finset.mem_filter.mp h).2
  · rw [count, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun _ h => congrArg f (Finset.mem_filter.mp h).2

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :=
  (side ν r l 0)^a * (side ν r l 1)^b

def both (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :=
  skew (pair ν r l a b + pair ν r l b a)

theorem Dominates.positive (h : Dominates Y X) : Positive Y := by
  have hp := Positive.smul (show 0 ≤ (1:ℝ)/2 by norm_num) (h.add.add h.sub)
  convert hp using 1
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_compare (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : r ≤ l) (a b : ℕ) : Compare (pair ν r l a b) (pair ν r l a b) :=
  ((side_compare ν hr 0).pow a).mul ((side_compare ν hr 1).pow b)

theorem skew_pair (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : r ≤ l) (a b : ℕ) : Positive (skew (pair ν r l a b)) :=
  (pair_compare ν hr a b).odd.positive

theorem both_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    both ν r l a b = skew (pair ν r l a b) + skew (pair ν r l b a) := by
  rw [both, skew, flip_add, add_sub_add_comm]
  rfl

theorem both_positive (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hr : r ≤ l) (a b : ℕ) : Positive (both ν r l a b) := by
  rw [both_eq]
  exact (skew_pair ν hr _ _).add (skew_pair ν hr _ _)

def word (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ) :=
  ∏ j, Signal.field (box r) (w j) (i j)

theorem word_compare (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin m → Fin 2)
    {w : Fin m → Site → ℝ} (hw : ∀ j, ∀ x ∈ box r, |w j x| ≤ (n:ℝ)/scale ν r) :
    Compare ((2*(n:ℝ))^m • pair ν r r (count i 0) (count i 1)) (word r i w) := by
  have h := Compare.prod (s := Finset.univ) fun j _ => compare_field ν n r (i j) (hw j)
  have he : (∏ j, (2*(n:ℝ)) • side ν r r (i j)) =
      (2*(n:ℝ))^m • ∏ j, side ν r r (i j) := by
    funext ω
    simp only [Finset.prod_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, mul_pow]
  rw [he, prod_colors i (side ν r r)] at h
  exact h

theorem word_le (hν : IsFreeBoundaryState betaChi ν) (s : ℕ) (i : Fin m → Fin 2)
    {w : Fin m → Site → ℝ} (hw : ∀ j, ∀ x ∈ box r, |w j x| ≤ (n:ℝ)/scale ν r) :
    mirror ν (skew (word r i w)) s ≤
      (2*(n:ℝ))^m * mirror ν (both ν r r (count i 0) (count i 1)) s := by
  have h := (word_compare ν i hw).odd
  have he (c : ℝ) (Z : Observable) : skew (c • Z) = c • skew Z := by
    rw [skew, skew, flip_smul, smul_sub]
  rw [he] at h
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2*(n:ℝ))^m), ← Shell.mirror_smul]
  apply Dominates.mirror_le _ hν
  refine h.enlarge ?_
  rw [both_eq, smul_add, add_sub_cancel_left]
  exact (skew_pair ν le_rfl _ _).smul (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
