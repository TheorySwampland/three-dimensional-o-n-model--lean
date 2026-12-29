module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look

/-! Conditional factorization for continuous tests of two separated
parts of a finite graph at fixed true spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.LayerBridge.Capacity
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Equator.Window.Bridge (Split)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

/-- No boundary condition is needed beyond the spins in the separator. -/
theorem mean_factor {g : NonGaussian.Bridge.Graph I E} {D U : Finset I} (h : Split g D U)
    {F G : (I → Spin 2) → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hU : DependsOn F (U : Set I)) (hW : DependsOn G ((U : Set I)ᶜ)) (ξ : I → Spin 2) :
    NonGaussian.Bridge.Prediction.mean g D (fun η => F η*G η) ξ =
      NonGaussian.Bridge.Prediction.mean g D F ξ * NonGaussian.Bridge.Prediction.mean g D G ξ := by
  let X (η : I → Spin 2) := F (splice D η ξ)
  let Y (η : I → Spin 2) := G (splice D η ξ)
  let W (η : I → Spin 2) := density g 1 (splice D η ξ)
  let f (p : (I → Spin 2) × (I → Spin 2)) := X p.1*Y p.1*W p.1*W p.2
  have hc : Continuous (fun η => splice D η ξ) :=
    (continuous_splice D).comp (continuous_id.prodMk continuous_const)
  have hw : Continuous W := (density_one g).comp hc
  have hx : Continuous X := hF.comp hc
  have hy : Continuous Y := hG.comp hc
  have hf : Continuous f := ((((hx.mul hy).mul hw).comp continuous_fst).mul (hw.comp continuous_snd))
  have he : (∫ η, X η*Y η*W η ∂LeeYang.prior I 2) * (∫ η, W η ∂LeeYang.prior I 2) =
      (∫ η, X η*W η ∂LeeYang.prior I 2) * (∫ η, Y η*W η ∂LeeYang.prior I 2) := by
    rw [mul_comm (∫ η, X η*W η ∂LeeYang.prior I 2),← integral_prod_mul,← integral_prod_mul]
    have hs := splice_preserving (N := 2) U
    refine Eq.trans ((congrArg (fun μ => ∫ p, f p ∂μ) hs.map_eq.symm).trans
      (integral_map hs.aemeasurable hf.aestronglyMeasurable)) ?_
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [f,X,Y,W]
    have hX : F (splice D (splice U p.1 p.2) ξ) = F (splice D p.2 ξ) :=
      hU fun _ hi => Split.exchange ξ (Or.inr hi) p.1 p.2
    have hY : G (splice D (splice U p.1 p.2) ξ) = G (splice D p.1 ξ) :=
      hW fun _ hi => Split.keep ξ (Or.inr hi) p.1 p.2
    rw [hX,hY,mul_assoc _ (density _ _ _), Split.product_density ξ h]
    ring
  change (∫ η, X η*Y η*W η ∂LeeYang.prior I 2) / (∫ η, W η ∂LeeYang.prior I 2) =
    ((∫ η, X η*W η ∂LeeYang.prior I 2) / (∫ η, W η ∂LeeYang.prior I 2)) *
      ((∫ η, Y η*W η ∂LeeYang.prior I 2) / (∫ η, W η ∂LeeYang.prior I 2))
  have hp : 0 < ∫ η, W η ∂LeeYang.prior I 2 := fixed_pos g D ξ 1
  field_simp
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
