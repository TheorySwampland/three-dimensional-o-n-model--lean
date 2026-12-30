module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Limit

/-! Organize the two parts of the diagonal first by insertion, and
then by motion time. All changes of order use product integrability
of the subtracted expression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}

theorem triple_order [SFinite μ] [SFinite ν] [SFinite ξ] {f : (X × Y) × Z → ℝ}
    (h : Integrable f ((μ.prod ν).prod ξ)) :
    Integrable (fun y => ∫ z, ∫ x, f ((x, y), z) ∂μ ∂ξ) ν ∧
      (∫ v, f v ∂(μ.prod ν).prod ξ) = ∫ y, ∫ z, ∫ x, f ((x, y), z) ∂μ ∂ξ ∂ν := by
  let g (v : X × Y × Z) := f ((v.1, v.2.1), v.2.2)
  have hp := measurePreserving_prodAssoc μ ν ξ
  have hg : Integrable g (μ.prod (ν.prod ξ)) :=
    (hp.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp h
  refine ⟨hg.integral_prod_right.integral_prod_left, ?_⟩
  exact (hp.integral_comp' g).trans
    ((integral_prod_symm g hg).trans (integral_prod _ hg.integral_prod_right))

theorem double_order [SFinite μ] [SFinite ν] [SFinite ξ]
    {g : (X × Y) × Z → ℝ} {f : ((X × Y) × Z) × Z → ℝ}
    (hg : Integrable g ((μ.prod ν).prod ξ))
    (hf : Integrable f (((μ.prod ν).prod ξ).prod ξ)) :
    (∫ v, g v ∂(μ.prod ν).prod ξ) + (∫ v, f v ∂((μ.prod ν).prod ξ).prod ξ) =
      ∫ z, ∫ y, (∫ x, g ((x, y), z) ∂μ) +
        (∫ q, ∫ x, f (((x, y), q), z) ∂μ ∂ξ) ∂ν ∂ξ := by
  rw [integral_prod_symm g hg, integral_prod_symm f hf,
    ← integral_add hg.integral_prod_right hf.integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_left_ae, hf.prod_left_ae] with z h₁ h₂
  obtain ⟨hi, he⟩ := triple_order h₂
  exact ((congrArg₂ (· + ·) (integral_prod_symm _ h₁) he).trans
    (integral_add h₁.integral_prod_right hi).symm)

theorem single_order [SFinite μ] [SFinite ν]
    {g : X × Y → ℝ} {f : (X × Y) × Y → ℝ}
    (hg : Integrable g (μ.prod ν)) (hf : Integrable f ((μ.prod ν).prod ν)) :
    (∫ v, g v ∂μ.prod ν) + (∫ v, f v ∂(μ.prod ν).prod ν) =
      ∫ z, (∫ x, g (x, z) ∂μ) + (∫ q, ∫ x, f ((x, q), z) ∂μ ∂ν) ∂ν := by
  rw [integral_prod_symm g hg, integral_prod_symm f hf,
    ← integral_add hg.integral_prod_right hf.integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_left_ae] with z hz
  exact congrArg (fun r => (∫ x, g (x, z) ∂μ) + r) (integral_prod_symm _ hz)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
