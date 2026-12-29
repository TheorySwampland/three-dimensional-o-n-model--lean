module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Integer
import Mathlib.Tactic.Linarith

/-! Integer half-space tests for a cap about the first coordinate
pole. Both a tuple and its inverse can be required to lie in the cap,
whose aperture may depend arbitrarily on the number of insertions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Filter
open QFTInfra.Foundation (Config)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {n q R : ℕ} {x : Config 2 n} {X : Fin n → Site}

def Cap (q R : ℕ) (X : Fin n → Site) : Prop :=
  ∀ i, (q:ℤ) * R < (q + 1 : ℤ) * X i 0

def Above (q : ℕ) (x : Config 2 n) : Prop :=
  ∀ i, (q:ℝ) < (q + 1 : ℝ) * x i 0

theorem Lift.cap (hx : Lift R x X) (hR : 0 < R) (ha : Above q x) : Cap q R X := by
  intro i
  apply (Int.cast_lt (R := ℝ)).mp
  push_cast
  rw [hx i 0, mul_left_comm, mul_comm (q : ℝ) (R:ℝ)]
  exact mul_lt_mul_of_pos_left (ha i) (Nat.cast_pos.mpr hR)

theorem Above.near (h : Above q x) : ∀ᶠ y in 𝓝 x, Above q y := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous (fun y : Config 2 n => (q + 1 : ℝ) * y i 0) := by fun_prop
  exact (hc.tendsto x).eventually_const_lt (h i)

theorem frame (q n : ℕ) : ∃ x : Config 2 n, Surface x ∧ positions x = x ∧ Above q x := by
  let t (i : Fin n) := ((q:ℝ) + ((i.val:ℝ) + 1) / (n+1:ℝ)) / (q+1:ℝ)
  have ht : StrictMono t := fun _ _ h => div_lt_div_of_pos_right
    (add_lt_add_right (div_lt_div_of_pos_right (add_lt_add_left (Nat.cast_lt.mpr h) _)
      (by positivity)) _) (by positivity)
  let x : Config 2 n := fun i => ![t i,Real.sqrt (1 - t i ^ 2),0]
  have hr (i : Fin n) : radius (x i) = 1 := by
    have h₁ : ((i.val:ℝ)+1)/(n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
      (add_le_add_left (Nat.cast_le.mpr i.isLt.le) _)
    have h₂ : t i ≤ 1 := (div_le_one (by positivity)).mpr (add_le_add_right h₁ _)
    have h₃ : 0 ≤ 1 - t i ^ 2 :=
      sub_nonneg.mpr (pow_le_one₀ (by unfold t; positivity) h₂)
    simp [radius, x, Fin.sum_univ_succ, Real.sq_sqrt h₃]
  refine ⟨x,⟨fun _ _ h => ht.injective (congrFun h 0),?_⟩,?_,?_⟩
  · simp only [size,hr,Finset.prod_const_one]
  · funext i
    change (radius (x i)^2)⁻¹ • x i = x i
    rw [hr,one_pow,inv_one,one_smul]
  intro i
  change (q:ℝ) < (q+1:ℝ)*t i
  unfold t
  rw [mul_div_cancel₀ _ (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
