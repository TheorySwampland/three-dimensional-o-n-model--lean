module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Intrinsic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.DiagonalDerivative

/-! On the original one-leg spectrum the translation coefficient of
the diamond generator is exactly the positive first energy moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Critical Margin
open Critical.Rotation (EnergyPoint)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Projection.Inversion (TwoPoint ordered)
open Projection (Inside)
open Transfer (diamond)
open scoped Topology InnerProductSpace

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {τ : Measure ℝ} {q B C Δ a b : ℝ}
    {F : RealTest}

theorem first_translation (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q) (hF : HasCompactSupport ⇑F) :
    first (diagonalKernel (spectralLeg σ F)) (translation F) = moment σ F := by
  let x := spectralLeg σ F
  have hx : Integrable (fun z => x z) σ := leg_integrable hm hq hcap hF
  have hw := read_memLp hm hq hcap hF
  have he : (fun z : EnergyPoint => z.1 * ‖x z‖^2) =ᵐ[σ]
      fun z => z.1 * ‖Reading.read (windowOf F) z‖^2 := by
    filter_upwards [spectralLeg_apply hw] with z hz
    rw [show x z = _ from hz]
  have hi : Integrable (fun z => z.1 * ‖x z‖^2) σ := by
    refine Integrable.congr ?_ he.symm
    simpa only [pow_one] using square_integrable hm hq hcap hF 1
  have hs := diagonalKernel_deriv x hi
  rw [integral_congr_ae he] at hs
  obtain ⟨hu,⟨K,hK,hsub⟩,hd⟩ := Transfer.translation_tangent hF
  have hv := (differentiate (u := fun s y => F (y - s • UniqueCFT.Diamond.time)) hu
    hK hsub hd (continuous_diagonalKernel hx)).2
  rw [← funext (diagonalKernel_shift hx hF hw)] at hv
  have hh := congrArg Complex.im (hv.unique hs)
  rw [Complex.I_mul_im, Complex.ofReal_re] at hh
  exact hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)}

theorem baseline (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q)
    (ht : TwoPoint J Δ C) (hΔ : 0 ≤ Δ)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hclose : closure (Projection.windows (spectralLeg σ) (diamond a b)) =
      (realWindows σ (diamond a b) : Set (Lp ℂ 2 σ)))
    (hab : 0 < a+b) (hf : Inside (diamond a b) F)
    (he : Endpoint (realWindows σ (diamond a b)) (spectralLeg σ F)) :
    let k := diagonalKernel (spectralLeg σ F)
    form (realWindows σ (diamond a b)) (spectralLeg σ F) =
      Projection.Axis.baseline (moment σ F) (first k (dilation Δ F)) (first k (special Δ F)) a b := by
  dsimp only
  rw [intrinsic hm hq hcap ht hΔ hleg hclose hab hf he,
    split (continuous_diagonalKernel (leg_integrable hm hq hcap hf.1)) hf.1,
    first_translation hm hq hcap hf.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
