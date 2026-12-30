module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
import Mathlib.Tactic.Ring

/-! The two resets of a conditional product applied to functions of one side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset (Table)
open MeasureTheory ProbabilityTheory Set

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B] (D : Table C A B)

local notation "L" => Lp ℂ 2 D.law

/-- The common record with the first or with the second side. -/
@[expose] def sideA (z : C × A × B) : C × A := (z.1, z.2.1)
@[expose] def sideB (z : C × A × B) : C × B := (z.1, z.2.2)

theorem sideA_measurable : Measurable (sideA : C × A × B → C × A) :=
  measurable_fst.prodMk measurable_snd.fst
theorem sideB_measurable : Measurable (sideB : C × A × B → C × B) :=
  measurable_fst.prodMk measurable_snd.snd

/-- The strictly positive weight of the two resets of a constant. -/
@[expose] def weightA (z : C × A) : ℂ := (D.r z.1 z.2 : ℂ) * ∫ a, (D.r z.1 a : ℂ) ∂D.μ z.1
@[expose] def weightB (z : C × B) : ℂ := (D.s z.1 z.2 : ℂ) * ∫ b, (D.s z.1 b : ℂ) ∂D.ν z.1

private theorem mean_ne {X : Type*} [MeasurableSpace X] (m : Measure X) [IsProbabilityMeasure m] {f : X → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 < f x) (h₁ : ∀ x, f x ≤ 1) : ∫ x, (f x : ℂ) ∂m ≠ 0 := by
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  have hi : Integrable f m := .of_bound hf.aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (hp x).le]; exact h₁ x)
  refine ((integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr ?_).ne'
  rw [show Function.support f = univ from eq_univ_of_forall fun x => (hp x).ne', measure_univ]
  exact one_pos

theorem meanA (c : C) : ∫ a, (D.r c a : ℂ) ∂D.μ c ≠ 0 :=
  mean_ne _ (D.measurable_r.comp measurable_prodMk_left) (D.r_pos c) (D.r_le c)
theorem meanB (c : C) : ∫ b, (D.s c b : ℂ) ∂D.ν c ≠ 0 :=
  mean_ne _ (D.measurable_s.comp measurable_prodMk_left) (D.s_pos c) (D.s_le c)

/-- The operator is the given reset on every representative. -/
@[expose] def Resets (T : L →L[ℂ] L) (F : (C × A × B → ℂ) → C × A × B → ℂ) : Prop :=
  ∀ (x : L) (f : C × A × B → ℂ), ⇑x =ᵐ[D.law] f → ⇑(T x) =ᵐ[D.law] F f

theorem const_ae : ⇑(Lp.const 2 D.law (1:ℂ)) =ᵐ[D.law] fun _ => 1 := Lp.coeFn_const 2 _ _

theorem right_factor (g : C × A → ℂ) : D.right (fun z => g (sideA z)) =
    fun z => g (sideA z) * weightB D (sideB z) := by
  funext z
  simp only [Table.right, sideA, sideB, weightB, integral_mul_const]
  ring

theorem left_factor (g : C × B → ℂ) : D.left (fun z => g (sideB z)) =
    fun z => g (sideB z) * weightA D (sideA z) := by
  funext z
  simp only [Table.left, sideA, sideB, weightA, integral_mul_const]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
