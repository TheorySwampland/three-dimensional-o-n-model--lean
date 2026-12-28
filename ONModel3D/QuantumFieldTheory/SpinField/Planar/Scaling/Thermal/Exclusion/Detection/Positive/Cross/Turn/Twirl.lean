module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Circle

/-! Rotation preserves the actual prediction cost and commutes with
reflection on every lattice plane. No action on radial vectors is assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction integral_freeCube_rotate
  gibbsAverage gibbsAverage_finite)
open Stress.Fixed.Construction (prediction_wall)
open Stress.Fixed.Construction.Displacement.Report (support)
open NonGaussian (betaChi)
open Wall (vacuum Observable)
open CenterPlane (observed condExp_eq_of_tests)
open Stiffness.Markov (given integral_mul_condExp stronglyMeasurable_of_dependsOn integrable_mul)
open Transfer (plane)

def twirl (a : Circle) (X : Observable) : Observable := X.comp (rotate a)

variable (a : Circle) {X : Observable} {n : ℕ} {S : Set Site}

theorem locality (hs : DependsOn X S) : DependsOn (twirl a X) S :=
  fun _ _ h => hs fun x hx => congrArg (rotateSpin (XY.spinMul a)) (h x hx)

theorem gibbs (X : Observable) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    gibbsAverage Λ (twirl a X) σ = gibbsAverage Λ X (rotate a σ) := by
  rw [gibbsAverage_finite (twirl a X).continuous.measurable,
    gibbsAverage_finite X.continuous.measurable]
  change _ = finiteExpectation betaChi Λ (XY.spinMul a ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion Λ (rotateConfig (XY.spinMul a) σ) η))
  rw [rotate_expectation]
  simp only [twirl,rotate,ContinuousMap.comp_apply,rotate_fill]
  rfl

theorem cost (hs : DependsOn X (box n : Set Site)) (hn : 0 < n) :
    prediction (twirl a X) n = prediction X n := by
  rw [prediction_wall (twirl a X).continuous.measurable,prediction_wall X.continuous.measurable]
  simp_rw [gibbs a X]
  have hh := (IsBoundedObservable.of_continuous X.continuous).gibbsAverage (box (n-1))
  exact integral_freeCube_rotate hh.1.abs
    (fun _ _ h => congrArg abs (support X.continuous.measurable hn hs h)) (XY.spinMul a)

theorem conditional (X : Observable) (S : Set Site) :
    given Transfer.law S (twirl a X) =ᵐ[vacuum] given Transfer.law S X ∘ rotate a := by
  have hm : Measurable[observed 2 S,observed 2 S] (rotate a) := fun _ hE =>
    ⟨(rotate a).continuous.measurable hE.1,fun _ _ he =>
      hE.2 _ _ fun x hx => congrArg (rotateSpin (XY.spinMul a)) (he x hx)⟩
  have hX := Wall.integrable X
  have hg : Integrable (given Transfer.law S X) vacuum := integrable_condExp
  refine condExp_eq_of_tests (Wall.integrable (twirl a X))
    ((preserving a).integrable_comp_of_integrable hg)
    (stronglyMeasurable_condExp.measurable.comp hm) fun T hT => ?_
  let Y := twirl a⁻¹ T
  have he (σ : SpinConfiguration 2) : T σ = Y (rotate a σ) := by
    change T σ = T (rotate a⁻¹ (rotate a σ))
    rw [rotate_mul,inv_mul_cancel,rotate_one]
  change (∫ σ, X (rotate a σ) * T σ ∂vacuum) =
    ∫ σ, given Transfer.law S X (rotate a σ) * T σ ∂vacuum
  simp only [he]
  rw [(preserving a).integral_comp (rotate a).measurableEmbedding (fun σ => X σ * Y σ),
    (preserving a).integral_comp (rotate a).measurableEmbedding
      (fun σ => given Transfer.law S X σ * Y σ)]
  exact integral_mul_condExp hX (stronglyMeasurable_of_dependsOn (locality a⁻¹ hT))
    (integrable_mul hX Y)

theorem wave_twirl (p : ℕ) (X : Observable) :
    wave p (twirl a X) = act a (wave p X) := by
  apply Lp.ext
  refine (wave_ae p _).trans (EventuallyEq.trans ?_ (act_ae a _).symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae (conditional a X (plane p)),
    (preserving a).quasiMeasurePreserving.ae (wave_ae p X)] with σ h₁ h₂
  exact h₁.trans h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
