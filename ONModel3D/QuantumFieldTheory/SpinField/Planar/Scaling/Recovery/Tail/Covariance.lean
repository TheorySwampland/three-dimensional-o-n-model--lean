module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match

/-! Conditional variation bounds the error in any bounded pairing
with a remote measurement. The comparison law keeps the actual
conditional marginals given the recorded band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail

open Filter MeasureTheory ProbabilityTheory Stress.Fixed.Gap.Report
open scoped ProbabilityTheory

variable {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace V]
    [Nonempty U] [Nonempty V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → U} {z : Ω → V} {R : Ω → Y} {f : U → ℝ} {g : V → ℝ}

def predict (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (R : Ω → Y)
    (f : U → ℝ) (y : Y) := ∫ u, f u ∂condDistrib x R μ y

theorem predict_test (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (R : Ω → Y)
    {B : ℝ} (hf : Test f B) : Test (predict μ x R f) B :=
  hf.averaged _

theorem covariance (hx : Measurable x) (hz : Measurable z) (hr : Measurable R)
    {B : ℝ} (hf : Test f B) (hg : Test g B) :
    |(∫ a, f (x a) * g (z a) ∂μ) -
      (∫ a, predict μ x R f (R a) * g (z a) ∂μ)| ≤ 2 * B^2 * error μ x z R := by
  let P := condDistrib (fun a => (x a,z a)) R μ
  let L := condDistrib x R μ
  let M := condDistrib z R μ
  let Q := L ×ₖ M
  let ρ := μ.map R
  let G (p : U × V) := f p.1 * g p.2
  let F (y : Y) := ∫ p, G p ∂P y
  let H (y : Y) := ∫ p, G p ∂Q y
  have hG : Test G (B * B) := hf.paired hg
  have hF : Test F (B * B) := hG.averaged P
  have hH : Test H (B * B) := hG.averaged Q
  have h₁ : (∫ a, f (x a) * g (z a) ∂μ) = ∫ y, F y ∂ρ := by
    have hone : Test (fun _ : Y => (1 : ℝ)) 1 :=
      ⟨measurable_const,fun _ => abs_one.le⟩
    simpa only [mul_one] using!
      disintegrate (μ := μ) (hx.prodMk hz) hr hG hone
  have h₂ : (∫ a, predict μ x R f (R a) * g (z a) ∂μ) = ∫ y, H y ∂ρ := by
    have he := disintegrate (μ := μ) hz hr hg (predict_test μ x R hf)
    simp_rw [mul_comm (g _)] at he
    refine he.trans (integral_congr_ae (.of_forall fun y => ?_))
    change (∫ v, g v ∂M y) * (∫ u, f u ∂L y) =
      ∫ p, f p.1 * g p.2 ∂(L ×ₖ M) y
    rw [Kernel.prod_apply,integral_prod_mul,mul_comm]
  have ht := variation_test P Q
  have he : error μ x z R = (∫ y, tvDist (P y) (Q y) ∂ρ) / 2 := by
    simp only [error,P,Q,L,M,Kernel.prod_apply,ρ,integral_div]
  rw [h₁,h₂,← integral_sub (hF.integrable _) (hH.integrable _),he]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((hF.integrable _).sub (hH.integrable _)).abs
      ((ht.integrable ρ).const_mul (B*B)) fun y =>
        hG.variation (μ := P y) (ν := Q y)).trans_eq ?_)
  rw [integral_const_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Tail
end
