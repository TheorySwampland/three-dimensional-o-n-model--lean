module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Operator
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Ring

/-! The positive reset of the second side of a conditional product is symmetric, keeps
the nonnegative functions and commutes with the functions of the first side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar (positive)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product (cut cut_ae)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset (Table)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset.Table
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

variable {C A B : Type*} [MeasurableSpace C] [MeasurableSpace A] [MeasurableSpace B] {D : Table C A B}
  {V : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law} (hV : Resets D V D.right)

private theorem integral_split {g : C × A × B → ℂ} (hg : Integrable g D.law) :
    ∫ z, g z ∂D.law = ∫ q, ∫ b, g (q.1, q.2, b) ∂D.ν q.1 ∂(D.ρ.compProd D.μ) := by
  have hp := right_preserving D
  have hg' : Integrable g (((D.ρ.compProd D.μ).compProd (D.ν.prodMkRight A)).map joinRight) := by rwa [hp.map_eq]
  have h₁ : ∫ z, g z ∂D.law = ∫ z, g z ∂(((D.ρ.compProd D.μ).compProd (D.ν.prodMkRight A)).map joinRight) := by
    rw [hp.map_eq]
  rw [h₁, integral_map hp.measurable.aemeasurable hg'.aestronglyMeasurable]
  exact Measure.integral_compProd (hg'.comp_measurable hp.measurable)

include hV

theorem right_commute (E : Set (C × A)) (hE : MeasurableSet E) :
    Commute V (cut D.law (sideA ⁻¹' E) (sideA_measurable hE)) := by
  refine ContinuousLinearMap.ext fun x => Lp.ext ?_
  have h₁ : ⇑(cut D.law (sideA ⁻¹' E) (sideA_measurable hE) x) =ᵐ[D.law]
      fun z => E.indicator (fun _ => (1:ℂ)) (sideA z) * x z := by
    filter_upwards [cut_ae D.law _ (sideA_measurable hE) x] with z hz
    rw [hz]
    by_cases h : sideA z ∈ E
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ sideA ⁻¹' E from h), one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ sideA ⁻¹' E from h), zero_mul]
  filter_upwards [hV _ _ h₁, hV x _ .rfl, cut_ae D.law _ (sideA_measurable hE) (V x)] with z e₁ e₂ e₃
  change V (cut D.law _ (sideA_measurable hE) x) z = cut D.law _ (sideA_measurable hE) (V x) z
  rw [e₁, e₃]
  have hr : D.right (fun z => E.indicator (fun _ => (1:ℂ)) (sideA z) * x z) z =
      E.indicator (fun _ => (1:ℂ)) (sideA z) * D.right (⇑x) z := by
    let c := E.indicator (fun _ => (1:ℂ)) (sideA z)
    have h : ∫ b, (D.s z.1 b : ℂ) * (c * x (z.1, z.2.1, b)) ∂D.ν z.1 =
        c * ∫ b, (D.s z.1 b : ℂ) * x (z.1, z.2.1, b) ∂D.ν z.1 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun b => by ring)
    change (D.s z.1 z.2.2 : ℂ) * ∫ b, (D.s z.1 b : ℂ) * (c * x (z.1, z.2.1, b)) ∂D.ν z.1 =
      c * ((D.s z.1 z.2.2 : ℂ) * ∫ b, (D.s z.1 b : ℂ) * x (z.1, z.2.1, b) ∂D.ν z.1)
    rw [h]
    ring
  rw [hr, ← e₂]
  by_cases h : sideA z ∈ E
  · rw [indicator_of_mem h, indicator_of_mem (show z ∈ sideA ⁻¹' E from h), one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ sideA ⁻¹' E from h), zero_mul]

theorem right_keeps : Keeps V := by
  intro x hx
  let f (z : C × A × B) : ℝ := max (x z).re 0
  have hf : ⇑x =ᵐ[D.law] fun z => (f z : ℂ) := by
    filter_upwards [hx] with z hz
    exact Complex.ext (max_eq_left hz.1).symm hz.2
  filter_upwards [hV x _ hf] with z hz
  have he : D.right (fun z => (f z : ℂ)) z =
      ((D.s z.1 z.2.2 * ∫ b, D.s z.1 b * f (z.1, z.2.1, b) ∂D.ν z.1 : ℝ) : ℂ) := by
    rw [Table.right, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  rw [hz, he]
  exact ⟨mul_nonneg (D.s_pos _ _).le (integral_nonneg fun b => mul_nonneg (D.s_pos _ _).le (le_max_right _ _)), rfl⟩

private theorem right_pair (x y : Lp ℂ 2 D.law) : ⟪y, V x⟫_ℂ =
    ∫ q, star (∫ b, (D.s q.1 b : ℂ) * y (q.1, q.2, b) ∂D.ν q.1) * (∫ b, (D.s q.1 b : ℂ) * x (q.1, q.2, b) ∂D.ν q.1)
      ∂(D.ρ.compProd D.μ) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) y (V x)
  have he : (fun z => ⟪y z, V x z⟫_ℂ) =ᵐ[D.law] fun z => star (y z) * D.right (⇑x) z := by
    filter_upwards [hV x _ .rfl] with z hz
    rw [hz, RCLike.inner_apply']
    rfl
  rw [L2.inner_def, integral_congr_ae he, integral_split (hi.congr he)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change ∫ b, star (y (q.1, q.2, b)) * ((D.s q.1 b : ℂ) * ∫ b', (D.s q.1 b' : ℂ) * x (q.1, q.2, b') ∂D.ν q.1) ∂D.ν q.1 = _
  simp only [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [map_mul, Complex.conj_ofReal, mul_comm]

theorem right_symmetric : V.adjoint = V := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [V.adjoint_inner_right, ← inner_conj_symm, right_pair hV y x, right_pair hV x y, ← integral_conj]
  refine integral_congr_ae (.of_forall fun q => ?_)
  simp only [Complex.star_def, map_mul, Complex.conj_conj, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
