module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Word
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Averaging the labels of resolved magnetic legs

A moment of a signed sum assigns one window and coordinate to each
position. Assignments at resolved positions can be summed independently
of every remaining matching. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

open FixedCenter.Large.Wick (matching matching_choose resolve matching_empty)

variable {ι X : Type} [DecidableEq ι]

private def refresh (i : ι) : (ι → X) × X ≃ (ι → X) × X where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

def assignment (m : X → ℝ) (B : X → X → ℝ) (S : Finset ι) (u : ι → X) : ℝ :=
  matching (fun i => m (u i)) (fun i j => B (u i) (u j)) S

theorem assignment_update (m : X → ℝ) (B : X → X → ℝ) {i : ι} {S : Finset ι}
    (hi : i ∉ S) (u : ι → X) (x : X) :
    assignment m B S (Function.update u i x) = assignment m B S u := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · simp only [assignment,matching_empty]
    have ht : i ∉ S.erase h.choose := fun hi' => hi (mem_of_mem_erase hi')
    have hs := erase_ssubset h.choose_spec
    have hu : h.choose ≠ i := fun e => hi (e ▸ h.choose_spec)
    unfold assignment
    rw [matching_choose h,matching_choose h,resolve,resolve,Function.update_of_ne hu]
    refine congrArg₂ (· + ·) (congrArg (_ * ·) (ih _ hs ht)) ?_
    refine sum_congr rfl fun y hy => ?_
    rw [Function.update_of_ne (show y ≠ i from fun e => ht (e ▸ hy))]
    exact congrArg (_ * ·) (ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) hs)
      (fun he => ht (mem_of_mem_erase he)))

variable [Fintype ι] [Fintype X] [Nonempty X]

theorem sum_one (i : ι) (m : X → ℝ) {f : (ι → X) → ℝ}
    (hf : ∀ u x, f (Function.update u i x) = f u) :
    (∑ u, m (u i) * f u) = (∑ x, m x) / Fintype.card X * ∑ u, f u := by
  have h := (refresh (X := X) i).sum_comp (fun p => m (p.1 i) * f p.1)
  simp only [Fintype.sum_prod_type,refresh,Equiv.coe_fn_mk,Function.update_self,hf,
    ← sum_mul,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm]
  simpa only [mul_assoc,← mul_sum] using h.symm

theorem sum_two {i j : ι} (hij : i ≠ j) (B : X → X → ℝ) {f : (ι → X) → ℝ}
    (hi : ∀ u x, f (Function.update u i x) = f u)
    (hj : ∀ u x, f (Function.update u j x) = f u) :
    (∑ u, B (u i) (u j) * f u) =
      (∑ x, ∑ y, B x y) / (Fintype.card X : ℝ) ^ 2 * ∑ u, f u := by
  have h := (refresh (X := X) i).sum_comp (fun p => B (p.1 i) (p.1 j) * f p.1)
  simp only [Fintype.sum_prod_type,refresh,Equiv.coe_fn_mk,Function.update_self,
    Function.update_of_ne hij.symm,hi,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  rw [sum_comm] at h
  simp_rw [fun x => sum_one j (B x) hj] at h
  rw [← sum_mul,← sum_div] at h
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (mul_left_cancel₀ hn) ?_
  rw [← h]
  field_simp

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
