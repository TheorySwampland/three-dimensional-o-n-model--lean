module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse.Action
import Mathlib.Tactic

/-! A closed mark replaces the axial part of the bond density by an
even function of its spin product. At an open mark, reflect both
endpoints together. No division by an opening probability is needed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse

open ExternalField (Profile)
open ExternalField.Decay (Internal tail head)
open FixedCenter.Large.Sign (flip abs_unit)
open ShortArm.Flag (axis bonds Bond prob)

variable {N : ℕ+} {a : Fin N} {Λ : Finset Site} {w : Profile N}
    {K : Type} [Fintype K] {J : K → ↥Λ → ℝ}

private theorem closed (β : ℝ) {u v : ℝ} (hu : |u| = |v|) :
    Real.exp (-(2 * β * max u 0)) * Real.exp (β * (u-v)) =
      Real.exp (-(2 * β * max v 0)) := by
  have hh (x : ℝ) : 2 * max x 0 = x + |x| := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    rw [max_eq_left h,abs_of_nonneg h]; ring
  rw [← Real.exp_add,mul_right_comm 2 β,mul_right_comm 2 β,hh,hh,hu]
  congr 1
  ring

private theorem single (β : ℝ) (A : Finset Bond) (ε : ↥Λ → ℤˣ) (σ : Pattern N Λ)
    (a : Fin N) (e : Internal Λ) (he : e.val ∈ A → ε (tail e) = ε (head e)) :
    let t := axis a σ
    let u := axis a (flip a ε σ)
    (if e.val ∈ A then prob β u e.val else 1 - prob β u e.val) *
        Real.exp (β * (product u e.val - product t e.val)) =
      if e.val ∈ A then prob β t e.val else 1 - prob β t e.val := by
  intro t u
  have hp (v : Site → ℝ) : prob β v e.val =
      1 - Real.exp (-(2 * β * max (product v e.val) 0)) := rfl
  by_cases h : e.val ∈ A
  · rw [ite_eq_left h,ite_eq_left h,hp,hp,show product u e.val = product t e.val from
      product_same a ε σ e (he h),sub_self,mul_zero,Real.exp_zero,mul_one]
  rw [ite_eq_right h,ite_eq_right h,hp,hp,sub_sub_cancel,sub_sub_cancel]
  apply closed
  dsimp only [t,u]
  rw [product_flip,abs_mul,abs_mul,abs_unit,abs_unit,one_mul,one_mul]

theorem balance (β : ℝ) (hw : ∀ z, w z a = 0) (A : Finset Bond) (ε : ↥Λ → ℤˣ)
    (σ : Pattern N Λ) (he : ∀ e : Internal Λ, e.val ∈ A → ε (tail e) = ε (head e))
    (hu : Wire.extra a J (flip a ε σ) = Wire.extra a J σ) :
    Flag.weight β (bonds Λ) (axis a (flip a ε σ)) A *
        Real.exp (Wire.action β a Λ w J (flip a ε σ)) =
      Flag.weight β (bonds Λ) (axis a σ) A * Real.exp (Wire.action β a Λ w J σ) := by
  rw [sub_eq_iff_eq_add.mp (action_change β hw ε σ hu),Real.exp_add,Real.exp_sum,
    ← mul_assoc,Flag.weight,Flag.weight,← Finset.prod_mul_distrib]
  exact congrArg (· * _) (Finset.prod_congr rfl fun e h => single β A ε σ a ⟨e,h⟩ (he _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reverse
