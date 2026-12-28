module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition

/-!
# Nonnegative polynomials in the folded coordinates

For each pair across the plane use the sum in either color. Use the
difference with the reflected spin first in color zero, and with the
original spin first in color one. The common sign convention allows
both differences to be made nonnegative at once.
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


abbrev M := (Parity.axial 0).point

@[simp] theorem M_M (x : Site) : M (M x) = x := (Parity.axial 0).involutive x

theorem M_apply (x : Site) (i : Fin 3) : M x i = if i = 0 then -x i else x i := by
  simp [M,Parity.point,Parity.axial]

@[simp] theorem M_zero (x : Site) : M x 0 = -x 0 := by rw [M_apply, ite_eq_left rfl]

theorem M_fixed {x : Site} (hx : x 0 = 0) : M x = x := by
  funext i
  rw [M_apply]
  split
  · subst i
    rw [hx, neg_zero]
  · rfl

theorem M_mem {x : Site} : M x ∈ box r ↔ x ∈ box r :=
  ⟨fun h => by simpa only [M_M] using (show M (M x) ∈ box r from (Parity.axial 0).mem h),
    (Parity.axial 0).mem⟩

theorem M_injective : Function.Injective M := Function.Involutive.injective M_M

def leg (i : Fin 2) (x : Site) : Observable := fun ω => (ω x).val i

def plus (i : Fin 2) (x : Site) : Observable := leg i x + leg i (M x)

def minus (i : Fin 2) (x : Site) : Observable :=
  if i = 0 then leg i (M x) - leg i x else leg i x - leg i (M x)

theorem continuous_leg (i : Fin 2) (x : Site) : Continuous (leg i x) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (i : Fin (2:ℕ+))).continuous.comp
    ((continuous_apply x : Continuous (fun ω : SpinConfiguration 2 => ω x)).subtypeVal)

@[simp] theorem plus_M (i : Fin 2) (x : Site) : plus i (M x) = plus i x := by
  rw [plus, plus, M_M, add_comm]

@[simp] theorem minus_M (i : Fin 2) (x : Site) : minus i (M x) = -minus i x := by
  unfold minus
  rw [M_M]
  split <;> rw [neg_sub]

@[simp] theorem minus_fixed (i : Fin 2) {x : Site} (hx : x 0 = 0) : minus i x = 0 := by
  simp [minus, M_fixed hx]

inductive Monomial : Observable → Prop
  | one : Monomial 1
  | plus (i : Fin 2) (x : Site) (hx : 0 ≤ x 0) : Monomial (Fold.plus i x)
  | minus (i : Fin 2) (x : Site) (hx : 0 ≤ x 0) : Monomial (Fold.minus i x)
  | mul {X Y : Observable} (hX : Monomial X) (hY : Monomial Y) : Monomial (X * Y)

theorem Monomial.continuous (h : Monomial X) : Continuous X := by
  induction h with
  | one => exact continuous_const
  | plus i x _ => exact (continuous_leg _ _).add (continuous_leg _ _)
  | minus i x _ =>
    unfold Fold.minus
    split <;> exact (continuous_leg _ _).sub (continuous_leg _ _)
  | mul _ _ hf hg => exact hf.mul hg

inductive Positive : Observable → Prop
  | basic {X : Observable} (h : Monomial X) : Positive X
  | smul {X : Observable} {a : ℝ} (ha : 0 ≤ a) (h : Positive X) : Positive (a • X)
  | add {X Y : Observable} (hX : Positive X) (hY : Positive Y) : Positive (X+Y)

namespace Positive

theorem continuous (h : Positive X) : Continuous X := by
  induction h with
  | basic h => exact h.continuous
  | smul _ _ hf => exact continuous_const.smul hf
  | add _ _ hf hg => exact hf.add hg

theorem one : Positive 1 := .basic .one

theorem zero : Positive 0 := by simpa using smul (le_refl (0:ℝ)) one

theorem plus (i : Fin 2) (x : Site) : Positive (Fold.plus i x) := by
  by_cases h : 0 ≤ x 0
  · exact .basic (.plus i x h)
  rw [← plus_M]
  exact .basic (.plus i (M x) (by rw [M_zero]; omega))

theorem minus (i : Fin 2) (x : Site) (hx : 0 ≤ x 0) : Positive (Fold.minus i x) :=
  .basic (.minus i x hx)

theorem mono_mul (h : Monomial X) (g : Positive Y) : Positive (X*Y) := by
  induction g with
  | basic h' => exact .basic (h.mul h')
  | smul ha _ ih => rw [mul_smul_comm]; exact smul ha ih
  | add _ _ ih il => rw [mul_add]; exact add ih il

theorem mul (h : Positive X) (g : Positive Y) : Positive (X*Y) := by
  induction h with
  | basic h' => exact mono_mul h' g
  | smul ha _ ih => rw [smul_mul_assoc]; exact smul ha ih
  | add _ _ ih il => rw [add_mul]; exact add ih il

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Observable}
    (h : ∀ i ∈ s, Positive (f i)) : Positive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _)) (ih fun _ hg => h _ (Finset.mem_insert_of_mem hg))

theorem pow (h : Positive X) (k : ℕ) : Positive (X^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

end Positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
