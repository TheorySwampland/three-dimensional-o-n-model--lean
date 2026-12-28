module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Parametric

/-! Posterior coordinate covariances for a white panel with arbitrary repetitions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

variable {I K E : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

/-- Pinned spins are taken from ξ, all other spins from the hidden draw. -/
def spin (ξ : I → Spin 2) (i : Fin 2) (a : I) (η : I → Spin 2) : ℝ :=
  coord i a (splice S η ξ)

omit [Fintype I] in
theorem spin_cont (ξ : I → Spin 2) (i : Fin 2) (a : I) : Continuous (spin S ξ i a) :=
  (coord_cont i a).comp ((continuous_splice S).comp (continuous_id.prodMk continuous_const))

omit [Fintype I] in
theorem spin_bound (ξ : I → Spin 2) (i : Fin 2) (a : I) (η : I → Spin 2) :
    |spin S ξ i a η| ≤ 1 :=
  Channel.coord_bound i a _

theorem spin_measurable (i : Fin 2) (a : I) :
    Measurable (fun p : (I → Spin 2) × (I → Spin 2) => spin S p.1 i a p.2) :=
  ((coord_cont i a).comp ((continuous_splice S).comp continuous_swap)).measurable

theorem hidden_measurable : Measurable (fun ξ => (hidden g S ξ).toMeasure) := by
  have hn : Measurable fun p : (I → Spin 2) × (I → Spin 2) =>
      NonGaussian.Bridge.Prediction.density g 1 (splice S p.2 p.1) :=
    ((NonGaussian.Bridge.Prediction.density_one g).comp
      ((continuous_splice S).comp continuous_swap)).measurable
  have hd : Measurable fun p : (I → Spin 2) × (I → Spin 2) =>
      NonGaussian.Bridge.Prediction.fixedVacuum g S p.1 1 :=
    ((NonGaussian.Bridge.Prediction.fixed_cont g S).comp
      (continuous_fst.prodMk continuous_const)).measurable
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable fun ξ => ((LeeYang.prior I 2).withDensity (fun η =>
    ENNReal.ofReal (NonGaussian.Bridge.Prediction.density g 1 (splice S η ξ) /
      NonGaussian.Bridge.Prediction.fixedVacuum g S ξ 1))) s
  simp only [withDensity_apply _ hs, ← lintegral_indicator hs]
  have hp : IsProbabilityMeasure (LeeYang.prior I 2) := Measure.pi.instIsProbabilityMeasure _
  have hs' : SFinite (LeeYang.prior I 2) := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have hm := ((hn.div hd).ennreal_ofReal.indicator (measurable_snd hs)).lintegral_prod_right'
    (ν := LeeYang.prior I 2)
  convert hm using 1
  funext ξ
  refine lintegral_congr fun η => ?_
  by_cases h : η ∈ s <;> simp [Set.indicator, h]

theorem cross_eq (A : Channel I K) (ξ : I → Spin 2) (i j : Fin 2) (a b : I) :
    cross (hidden g S ξ) (A.scalar S ξ) (spin S ξ i a) (spin S ξ j b) =
      ∫ y, |A.cov g S ξ y i j a b| ^ 2 ∂A.reports g S ξ := by
  rw [cross_observed _ (fun u => (A.scalar_cont S ξ u).measurable)
    (spin_cont S ξ i a).measurable (spin_cont S ξ j b).measurable]
  simp only [sq_abs]
  rfl

theorem integral_cross (A : Channel I K) (i j : Fin 2) (a b : I) :
    (∫ ξ, cross (hidden g S ξ) (A.scalar S ξ) (spin S ξ i a) (spin S ξ j b)
      ∂(pins g S).toMeasure) = A.moment g S i j a b 2 := by
  exact integral_congr_ae (.of_forall fun ξ => cross_eq g S A ξ i j a b)

theorem integral_cross_scaled (A : Channel I K) (i j : Fin 2) (a b : I) (u v : ℝ) :
    (∫ ξ, cross (hidden g S ξ) (A.scalar S ξ)
      (fun x => u * spin S ξ i a x) (fun x => v * spin S ξ j b x)
      ∂(pins g S).toMeasure) = (u * v) ^ 2 * A.moment g S i j a b 2 := by
  simp_rw [fun ξ => cross_const_mul (hidden g S ξ) (A.scalar S ξ)
    (spin S ξ i a) (spin S ξ j b) u v]
  rw [integral_const_mul, integral_const_mul, integral_cross g S A, mul_pow, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
