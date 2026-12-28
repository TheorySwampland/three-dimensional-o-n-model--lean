module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Power

/-!
# Composition of the special conformal paths

The inversion formula gives the composition law for the coordinates
everywhere. Cancellation of the intermediate primary factor is used
only away from its pole.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {y : Config 2 m} {i : Fin 3} {t : ℝ}

theorem distinct_twist (hy : Function.Injective (withCenter y))
    (hp : ∀ j, pole (y j) i t ≠ 0) :
    Function.Injective (withCenter (twist y i t)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,?_⟩
  · rintro ⟨k,hk⟩
    exact inv_ne (hp k) hk
  · intro k j he
    have h : pole (y k) i t = pole (y j) i t := inv_injective he
    exact (Fin.cons_injective_iff.mp hy).2
      (Insertion.Radial.inv_injective (sub_left_inj.mp h))

theorem pole_add (x : Point 2) (i : Fin 3) (t u : ℝ) :
    pole (inversion (pole x i t)) i u = pole x i (t+u) := by
  simp only [pole,inv_twice,add_smul,sub_sub]

theorem twist_add (y : Config 2 m) (i : Fin 3) (t u : ℝ) :
    twist (twist y i t) i u = twist y i (t+u) := by
  funext k
  simp only [twist,pole_add]

theorem factor_add (Δ : ℝ) {x : Point 2} (hp : pole x i t ≠ 0) (u : ℝ) :
    factor Δ x i t * factor Δ (inversion (pole x i t)) i u =
      factor Δ x i (t+u) := by
  have hr := Geometry.radius_pos hp
  unfold factor
  rw [pole_add,inv_radius hp,Real.inv_rpow hr.le,← Real.rpow_neg hr.le,
    div_mul_div_comm,mul_comm (radius x ^ (2*Δ))]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne'

theorem multiplier_add (Δ : ℝ) (hp : ∀ j, pole (y j) i t ≠ 0) (u : ℝ) :
    Insertion.Radial.multiplier Δ y i t * Insertion.Radial.multiplier Δ (twist y i t) i u = Insertion.Radial.multiplier Δ y i (t+u) := by
  unfold Insertion.Radial.multiplier
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => factor_add Δ (hp j) u

theorem multiplier_zero_of_ne (Δ : ℝ) (hy : ∀ j, y j ≠ 0) (i : Fin 3) :
    Insertion.Radial.multiplier Δ y i 0 = 1 := Finset.prod_eq_one fun j _ => factor_zero Δ (hy j) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
