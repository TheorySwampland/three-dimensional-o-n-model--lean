module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match

/-! Comparison of a report's conditional law with its product of marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus

open MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
  [MeasurableSpace V] [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace V]
  [Nonempty U] [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {u : Ω → U} {v : Ω → V} {R : Ω → Y}

/-- Keep the report law and replace the conditional law of the walls by the product. -/
def productMean (μ : Measure Ω) [IsProbabilityMeasure μ] (u : Ω → U)
    (v : Ω → V) (R : Ω → Y) (f : U → ℝ) (g : V → ℝ) (w : Y → ℝ) : ℝ :=
  ∫ y, (∫ a, f a ∂condDistrib u R μ y) * (∫ b, g b ∂condDistrib v R μ y) * w y
    ∂μ.map R

theorem product_error (hu : Measurable u) (hv : Measurable v) (hR : Measurable R)
    {f : U → ℝ} {g : V → ℝ} {w : Y → ℝ} {A B : ℝ}
    (hf : Test f A) (hg : Test g B) (hw : Test w 1) :
    |(∫ ω, f (u ω)*g (v ω)*w (R ω) ∂μ) - productMean μ u v R f g w| ≤
      2*(A*B)*error μ u v R := by
  let P := condDistrib (fun ω => (u ω,v ω)) R μ
  let L := condDistrib u R μ
  let M := condDistrib v R μ
  let Q := L ×ₖ M
  let ξ := μ.map R
  let F := fun y => ∫ p, f p.1*g p.2 ∂P y
  let G := fun y => ∫ p, f p.1*g p.2 ∂Q y
  have hfg := hf.paired hg
  have hF := (hfg.averaged P).mul hw
  have hG := (hfg.averaged Q).mul hw
  have htv := variation_test P Q
  have hfactor (y : Y) : G y = (∫ a, f a ∂L y)*(∫ b, g b ∂M y) := by
    change (∫ p, f p.1*g p.2 ∂Q y) = _
    rw [show Q y = (L y).prod (M y) from Kernel.prod_apply _ _ _,integral_prod_mul]
  have hprod : productMean μ u v R f g w = ∫ y, G y*w y ∂ξ := by
    simp only [productMean, ξ, hfactor, L, M]
  have herr : error μ u v R = (∫ y, tvDist (P y) (Q y) ∂ξ)/2 := by
    simp only [error,P,Q,L,M,ξ,Kernel.prod_apply,integral_div]
  rw [disintegrate (hu.prodMk hv) hR hfg hw,hprod,herr,
    ← integral_sub (hF.integrable ξ) (hG.integrable ξ)]
  refine abs_integral_le_integral_abs.trans ?_
  have hpoint (y : Y) : |F y*w y-G y*w y| ≤ (A*B)*tvDist (P y) (Q y) := by
    rw [← sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw.2 y)).trans hfg.variation
  have hb := integral_mono ((hF.integrable ξ).sub (hG.integrable ξ)).abs
    ((htv.integrable ξ).const_mul (A*B)) hpoint
  simp only [Pi.sub_apply,integral_const_mul] at hb
  exact hb.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Annulus
