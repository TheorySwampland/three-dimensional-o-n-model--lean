module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Local integral tests detect positivity and the zero vector on complex L². -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem inner_real_left {a b : ℂ} (ha : a.im = 0) :
    (⟪a, b⟫_ℂ).re = a.re * b.re ∧ (⟪a, b⟫_ℂ).im = a.re * b.im := by
  rw [RCLike.inner_apply']
  change (star a * b).re = _ ∧ (star a * b).im = _
  simp [Complex.mul_re, Complex.mul_im, ha]

theorem vector_zero_of_local_positive (x y v : Lp ℂ 2 μ)
    (hx : ∀ᵐ z ∂μ, 0 < (x z).re ∧ (x z).im = 0)
    (hy : ∀ᵐ z ∂μ, 0 < (y z).re ∧ (y z).im = 0)
    (hlocal : ∀ s : Set X, MeasurableSet s →
      0 ≤ (∫ z in s, ⟪y z, v z⟫_ℂ ∂μ).re ∧ (∫ z in s, ⟪y z, v z⟫_ℂ ∂μ).im = 0)
    (hxy : ⟪x, v⟫_ℂ = 0) : v = 0 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) y v
  have hr : ∀ᵐ z ∂μ, 0 ≤ (⟪y z, v z⟫_ℂ).re :=
    ae_nonneg_of_forall_setIntegral_nonneg hi.re fun s hs _ => by
      change 0 ≤ ∫ z in s, RCLike.re ⟪y z, v z⟫_ℂ ∂μ
      rw [integral_re hi.integrableOn]
      exact (hlocal s hs).1
  have hm : (fun z => (⟪y z, v z⟫_ℂ).im) =ᵐ[μ] 0 :=
    hi.im.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => by
      rw [integral_im hi.integrableOn]
      exact (hlocal s hs).2
  have hv : ∀ᵐ z ∂μ, 0 ≤ (v z).re ∧ (v z).im = 0 := by
    filter_upwards [hy, hr, hm] with z hy hr hm
    rw [(inner_real_left hy.2).1] at hr
    change (⟪y z, v z⟫_ℂ).im = 0 at hm
    rw [(inner_real_left hy.2).2] at hm
    exact ⟨nonneg_of_mul_nonneg_right hr hy.1, (mul_eq_zero.mp hm).resolve_left hy.1.ne'⟩
  have hxv : ∀ᵐ z ∂μ, 0 ≤ (⟪x z, v z⟫_ℂ).re := by
    filter_upwards [hx, hv] with z hx hv
    rw [(inner_real_left hx.2).1]
    exact mul_nonneg hx.1.le hv.1
  have hix := L2.integrable_inner (𝕜 := ℂ) x v
  have hzero : ∫ z, (⟪x z, v z⟫_ℂ).re ∂μ = 0 :=
    (integral_re hix).trans (congrArg Complex.re ((L2.inner_def x v).symm.trans hxy))
  have hvan := (integral_eq_zero_iff_of_nonneg_ae hxv hix.re).mp hzero
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  filter_upwards [hx, hv, hvan] with z hx hv hvan
  change (⟪x z, v z⟫_ℂ).re = 0 at hvan
  rw [(inner_real_left hx.2).1] at hvan
  exact Complex.ext ((mul_eq_zero.mp hvan).resolve_left hx.1.ne') hv.2

theorem vector_zero_of_local_zero (y v : Lp ℂ 2 μ) (hy : ∀ᵐ z ∂μ, y z ≠ 0)
    (hlocal : ∀ s : Set X, MeasurableSet s → (∫ z in s, ⟪y z, v z⟫_ℂ ∂μ) = 0) : v = 0 := by
  have h := (L2.integrable_inner (𝕜 := ℂ) y v).ae_eq_zero_of_forall_setIntegral_eq_zero
    (fun s hs _ => hlocal s hs)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  filter_upwards [h, hy] with z hz hy
  change ⟪y z, v z⟫_ℂ = 0 at hz
  rw [RCLike.inner_apply] at hz
  change v z * star (y z) = 0 at hz
  exact (mul_eq_zero.mp hz).resolve_right (star_ne_zero.mpr hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
