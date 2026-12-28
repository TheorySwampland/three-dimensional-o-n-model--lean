module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Order

/-!
# Separate comparison of the two mirror parities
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


variable {U V : Observable} {a : ℝ}

def flip (X : Observable) : Observable := fun ω => X (ω ∘ M)

def symm (X : Observable) := X + flip X

def skew (X : Observable) := X - flip X

@[simp] theorem flip_leg (i : Fin 2) (x : Site) :
    flip (leg i x) = leg i (M x) := rfl

@[simp] theorem flip_flip (X : Observable) : flip (flip X) = X := by
  funext ω
  exact congrArg X (funext fun x => congrArg ω (M_M x))

@[simp] theorem flip_mul (X Y : Observable) : flip (X * Y) = flip X * flip Y := rfl

@[simp] theorem flip_add (X Y : Observable) : flip (X + Y) = flip X + flip Y := rfl

@[simp] theorem flip_sub (X Y : Observable) : flip (X - Y) = flip X - flip Y := rfl

@[simp] theorem flip_smul (a : ℝ) (X : Observable) : flip (a • X) = a • flip X := rfl

theorem flip_sum {ι : Type*} (s : Finset ι) (f : ι → Observable) :
    flip (∑ i ∈ s, f i) = ∑ i ∈ s, flip (f i) := by
  funext ω
  simp only [flip, Finset.sum_apply]

@[simp] theorem skew_flip (X : Observable) : skew (flip X) = -skew X := by
  rw [skew, flip_flip, skew, neg_sub]

theorem flip_skew (X : Observable) : flip (skew X) = -skew X := by
  rw [skew, flip_sub, flip_flip, neg_sub]

theorem symm_mul (X Y : Observable) :
    symm (X*Y) = (1/2:ℝ) • (symm X * symm Y + skew X * skew Y) := by
  funext ω
  simp only [symm, skew, flip_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem skew_mul (X Y : Observable) :
    skew (X*Y) = (1/2:ℝ) • (symm X * skew Y + skew X * symm Y) := by
  funext ω
  simp only [symm, skew, flip_mul, Pi.mul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

structure Compare (Y X : Observable) : Prop where
  even : Dominates (symm Y) (symm X)
  odd : Dominates (skew Y) (skew X)

namespace Compare

theorem mul (h : Compare Y X) (g : Compare V U) : Compare (Y*V) (X*U) := by
  constructor
  · rw [symm_mul, symm_mul]
    exact ((h.even.mul g.even).combine (h.odd.mul g.odd)).smul (by norm_num)
  · rw [skew_mul, skew_mul]
    exact ((h.even.mul g.odd).combine (h.odd.mul g.even)).smul (by norm_num)

theorem one : Compare 1 1 := by
  have he : flip 1 = 1 := rfl
  constructor
  · exact .refl (Positive.one.add Positive.one)
  · rw [skew, he, sub_self]
    exact .refl .zero

theorem pow (h : Compare Y X) (k : ℕ) : Compare (Y^k) (X^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem prod {ι : Type*} {s : Finset ι} {f g : ι → Observable}
    (h : ∀ i ∈ s, Compare (g i) (f i)) :
    Compare (∏ i ∈ s, g i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h i (Finset.mem_insert_self _ _)) (ih fun _ hg => h _ (Finset.mem_insert_of_mem hg))

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → Observable}
    (h : ∀ i ∈ s, Compare (g i) (f i)) :
    Compare (∑ i ∈ s, g i) (∑ i ∈ s, f i) := by
  constructor
  · simp only [symm, flip_sum, ← Finset.sum_add_distrib]
    exact Dominates.sum fun i hi => (h i hi).even
  · simp only [skew, flip_sum, ← Finset.sum_sub_distrib]
    exact Dominates.sum fun i hi => (h i hi).odd

end Compare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
