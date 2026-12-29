module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Multiplication by a measurable real contraction on complex L². -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet

open MeasureTheory
open scoped InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
    (hF : Measurable F) (hb : ∀ ω, |F ω| ≤ 1)

include hb in
private theorem point_norm (X : Lp ℂ 2 μ) (ω : Ω) :
    ‖(F ω : ℂ) * X ω‖ ≤ ‖X ω‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)

include hF hb in
private theorem product_mem (X : Lp ℂ 2 μ) :
    MemLp (fun ω => (F ω : ℂ) * X ω) 2 μ :=
  (Lp.memLp X).mono ((Complex.continuous_ofReal.measurable.comp hF).aestronglyMeasurable.mul
    (Lp.memLp X).aestronglyMeasurable) (.of_forall (point_norm μ F hb X))

private def product (X : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (product_mem μ F hF hb X).toLp (fun ω => (F ω : ℂ) * X ω)

private theorem product_ae (X : Lp ℂ 2 μ) :
    ⇑(product μ F hF hb X) =ᵐ[μ] fun ω => (F ω : ℂ) * X ω :=
  (product_mem μ F hF hb X).coeFn_toLp

private theorem product_norm (X : Lp ℂ 2 μ) : ‖product μ F hF hb X‖ ≤ ‖X‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [product_ae μ F hF hb X] with ω hω
  rw [hω]
  exact point_norm μ F hb X ω

/-- Multiply by a real function of absolute value at most one. -/
def mul : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := product μ F hF hb
      map_add' := fun X Y => by
        apply Lp.ext
        filter_upwards [product_ae μ F hF hb (X+Y),product_ae μ F hF hb X,
          product_ae μ F hF hb Y,Lp.coeFn_add X Y,
          Lp.coeFn_add (product μ F hF hb X) (product μ F hF hb Y)]
          with ω hZ hX hY hsum hw
        rw [hZ,hsum,hw,Pi.add_apply,Pi.add_apply,hX,hY,mul_add]
      map_smul' := fun c X => by
        apply Lp.ext
        filter_upwards [product_ae μ F hF hb (c • X),product_ae μ F hF hb X,
          Lp.coeFn_smul c X,Lp.coeFn_smul c (product μ F hF hb X)]
          with ω hZ hX hscalar hw
        simp only [RingHom.id_apply] at hw ⊢
        rw [hZ,hscalar,hw,Pi.smul_apply,Pi.smul_apply,hX,smul_eq_mul,smul_eq_mul,mul_left_comm] }
  L.mkContinuous 1 fun X => by
    change ‖product μ F hF hb X‖ ≤ 1 * ‖X‖
    rw [one_mul]
    exact product_norm μ F hF hb X

theorem mul_ae (X : Lp ℂ 2 μ) :
    ⇑(mul μ F hF hb X) =ᵐ[μ] fun ω => (F ω : ℂ) * X ω :=
  product_ae μ F hF hb X

theorem mul_norm : ‖mul μ F hF hb‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X =>
    (product_norm μ F hF hb X).trans_eq (one_mul _).symm

theorem mul_adjoint : (mul μ F hF hb).adjoint = mul μ F hF hb := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro X Y
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mul_ae μ F hF hb X,mul_ae μ F hF hb Y] with ω hX hY
  rw [hX,hY]
  change ⟪(F ω : ℂ) • X ω,Y ω⟫_ℂ = ⟪X ω,(F ω : ℂ) • Y ω⟫_ℂ
  rw [inner_smul_left,inner_smul_right]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet
end
