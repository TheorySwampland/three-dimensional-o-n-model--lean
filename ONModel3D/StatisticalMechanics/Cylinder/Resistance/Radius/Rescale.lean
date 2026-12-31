module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Drag
import Mathlib.Tactic

/-! Only scale the sites in the finite interior. In these coordinates a
visit of the open path extracts the squared amplitude at the step origin,
even if that amplitude vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Function Finset Sign
open FixedCenter.Large

variable {I : Type} [DecidableEq I] {U : Finset I} {x : I → ℝ} {z : ↥U → ℝ}

def vary (x : I → ℝ) (z : ↥U → ℝ) (i : I) :=
  if hi : i ∈ U then z ⟨i,hi⟩ * x i else x i

theorem vary_one (U : Finset I) (x : I → ℝ) : vary x (1 : ↥U → ℝ) = x := by
  funext i
  unfold vary
  split <;> simp

theorem vary_at (x : I → ℝ) (z : ↥U → ℝ) (i : ↥U) : vary x z i.val = z i * x i.val := by
  rw [vary,dite_eq_left i.property]

theorem vary_le (x : I → ℝ) (hz : ∀ i, |z i| ≤ 1) : |vary x z| ≤ |x| := by
  intro i
  change |vary x z i| ≤ |x i|
  rw [vary]
  split
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hz _)
  exact le_rfl

theorem continuous_vary (x : I → ℝ) : Continuous (vary (U := U) x) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ U
  · simp only [vary,dite_eq_left hi]
    exact (continuous_apply _).mul continuous_const
  simp only [vary,dite_eq_right hi]
  exact continuous_const

theorem vary_update (x : I → ℝ) (z : ↥U → ℝ) (i : ↥U) (t : ℝ) :
    vary x (update z i t) = update (vary x z) i.val (t * x i.val) := by
  funext k
  by_cases hki : k = i.val
  · subst k
    rw [vary_at,update_self,update_self]
  rw [update_of_ne hki]
  by_cases hk : k ∈ U
  · have h : (⟨k,hk⟩ : ↥U) ≠ i := fun he => hki (congrArg Subtype.val he)
    simp only [vary,dite_eq_left hk,update_of_ne h]
  simp only [vary,dite_eq_right hk]

theorem sweep (f : (I → ℝ) → ℝ) (x : I → ℝ) (z : ↥U → ℝ) (i : ↥U) :
    Wick.sweep i.val f (vary x z) =
      Wick.sweep i (fun r => x i.val ^ 2 * f (vary x r)) z := by
  have he := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := z i)
    (f := fun t => f (update (vary x z) i.val t)) (x i.val)
  rw [zero_mul] at he
  rw [Wick.sweep,Wick.sweep,vary_at,intervalIntegral.integral_const_mul]
  simp only [vary_update]
  rw [← he]
  ring

variable [Fintype I] {A : I → I → ℝ} {c : I → ℝ}

theorem mass_le (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)
    (x : I → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    mass A c (vary x z) ≤ mass A c x := by
  rw [← mass_abs (vary x z),← mass_abs (A := A) (c := c) x]
  exact (mass_cone hA hc).mono (abs_nonneg _) (vary_le x hz)

theorem first_le (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, |x i| ≤ 1) (hz : ∀ i, |z i| ≤ 1) (i : I) :
    first A c i (vary x z) ≤ mass A c x := by
  have hu : m A c (vary x z) i ≤ 1 :=
    (le_abs_self _).trans ((abs_m_le hs _ _).trans ((vary_le x hz i).trans (hx i)))
  rw [m,div_le_iff₀ (mass_pos _),one_mul] at hu
  exact hu.trans (mass_le hA hc x hz)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
