module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

/-! Telescope one lattice coordinate at a time in a moving table.
The error is paid against the sum of the actual coordinate displacements,
without differentiating a rounded point or any exterior reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk

private theorem ascending {f : ℤ → ℝ} {a b : ℤ} {D : ℝ} (hab : a ≤ b)
    (h : ∀ j ∈ Set.Icc a b, |f (j+1)-f j| ≤ D) :
    |f b - f a| ≤ |(b:ℝ)-a| * D := by
  have hs (n : ℕ) (hn : a+n ≤ b) : |f (a+n)-f a| ≤ (n:ℝ)*D := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := h (a+n) ⟨by omega,by omega⟩
      have hi := ih (by omega)
      rw [Nat.cast_succ,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ D]
      exact (abs_sub_le _ (f (a+n)) _).trans (add_le_add hp hi)
  have he := hs (b-a).toNat (by omega)
  rw [show a+((b-a).toNat:ℤ) = b by omega] at he
  have hh : ((b-a).toNat:ℝ) = (b:ℝ)-a := by
    exact_mod_cast (show ((b-a).toNat:ℤ) = b-a by omega)
  rw [hh] at he
  rwa [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab : (a:ℝ) ≤ b))]

private theorem line {f : ℤ → ℝ} {a b : ℤ} {D : ℝ}
    (h : ∀ j ∈ Set.uIcc a b, |f (j+1)-f j| ≤ D) :
    |f b - f a| ≤ |(b:ℝ)-a| * D := by
  rcases le_total a b with h₁ | h₁
  · rw [Set.uIcc_of_le h₁] at h
    exact ascending h₁ h
  rw [Set.uIcc_of_ge h₁] at h
  rw [abs_sub_comm,abs_sub_comm (b:ℝ)]
  exact ascending h₁ h

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem box {f : (I → ℤ) → ℝ} {a b : I → ℤ} {D : ℝ}
    (h : ∀ z : I → ℤ, (∀ i, z i ∈ Set.uIcc (a i) (b i)) →
      ∀ i, |f (Function.update z i (z i+1)) - f z| ≤ D) :
    |f b - f a| ≤ ∑ i, |(b i:ℝ)-a i| * D := by
  let z (s : Finset I) (i : I) := if i ∈ s then b i else a i
  have hs (s : Finset I) : |f (z s) - f a| ≤ ∑ i ∈ s, |(b i:ℝ)-a i| * D := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      have hu (u : ℤ) (hu : u ∈ Set.uIcc (a i) (b i)) :
          ∀ j, Function.update (z s) i u j ∈ Set.uIcc (a j) (b j) := by
        intro j
        by_cases he : j = i
        · simpa only [he,Function.update_self] using hu
        rw [Function.update_of_ne he]
        unfold z
        split
        · exact Set.right_mem_uIcc
        exact Set.left_mem_uIcc
      have he : |f (Function.update (z s) i (b i)) - f (Function.update (z s) i (a i))| ≤
          |(b i:ℝ)-a i| * D := by
        apply line (f := fun u => f (Function.update (z s) i u))
        intro j hj
        simpa only [Function.update_self,Function.update_idem] using h _ (hu j hj) i
      have h₁ : Function.update (z s) i (b i) = z (insert i s) := by
        funext j
        by_cases hji : j = i <;> simp [z,hji]
      have h₂ : Function.update (z s) i (a i) = z s := by
        funext j
        by_cases hji : j = i <;> simp [z,hji,hi]
      rw [h₁,h₂] at he
      rw [Finset.sum_insert hi]
      exact (abs_sub_le _ (f (z s)) _).trans (add_le_add he ih)
  simpa [z] using hs Finset.univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Walk
