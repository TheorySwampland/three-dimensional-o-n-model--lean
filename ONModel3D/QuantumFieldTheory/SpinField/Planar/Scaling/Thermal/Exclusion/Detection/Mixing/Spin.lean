module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Frame

/-! The internal quarter turn commutes with conditioning on any set
of sites, and hence with the observed wave on every lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open CenterPlane (observed condExp_eq_of_tests)
open Stiffness.Markov (given integral_mul_condExp
  stronglyMeasurable_of_dependsOn integrable_mul reindex)
open Positive.Transfer (plane)
open Positive.Cross (Space wave backward wave_ae)
open LayerBridge.Twist (quarter)

def spin : Space →ₗᵢ[ℝ] Space := Lp.compMeasurePreservingₗᵢ ℝ _ turn_preserving

def spun (X : Observable) : Observable := X.comp turn

theorem turn_observed (S : Set Site) :
    Measurable[observed 2 S,observed 2 S] turn := fun _ hE =>
  ⟨turn.continuous.measurable hE.1,fun _ _ he =>
    hE.2 _ _ fun x hx => congrArg (rotateSpin (XY.spinMul quarter)) (he x hx)⟩

theorem turn_back (σ : SpinConfiguration 2) : turn.symm σ = turn (turn (turn σ)) :=
  turn.injective ((turn.apply_symm_apply σ).trans (turn_four σ).symm)

theorem turn_given (X : Observable) (S : Set Site) :
    given Positive.Transfer.law S (spun X) =ᵐ[vacuum] given Positive.Transfer.law S X ∘ turn := by
  have hX := Wall.integrable X
  have hg : Integrable (given Positive.Transfer.law S X) vacuum := integrable_condExp
  refine condExp_eq_of_tests (Wall.integrable (spun X))
    (turn_preserving.integrable_comp_of_integrable hg)
    (stronglyMeasurable_condExp.measurable.comp (turn_observed S)) fun T hT => ?_
  let Y : Observable := T.comp turn.symm
  have hY : DependsOn Y S := by
    change DependsOn (⇑T ∘ ⇑turn.symm) S
    rw [show ⇑turn.symm = fun σ => turn (turn (turn σ)) from funext turn_back]
    exact rotate_depends (rotate_depends (rotate_depends hT))
  have he (σ : SpinConfiguration 2) : T σ = Y (turn σ) :=
    congrArg T (turn.symm_apply_apply σ).symm
  change (∫ σ, X (turn σ) * T σ ∂vacuum) =
    ∫ σ, given Positive.Transfer.law S X (turn σ) * T σ ∂vacuum
  simp only [he]
  rw [turn_preserving.integral_comp turn.measurableEmbedding (fun σ => X σ * Y σ),
    turn_preserving.integral_comp turn.measurableEmbedding
      (fun σ => given Positive.Transfer.law S X σ * Y σ)]
  exact integral_mul_condExp hX (stronglyMeasurable_of_dependsOn hY) (integrable_mul hX Y)

theorem wave_spun (p : ℕ) (X : Observable) : wave p (spun X) = spin (wave p X) := by
  apply Lp.ext
  refine (wave_ae p _).trans (EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving _ turn_preserving).symm)
  filter_upwards [(backward p).quasiMeasurePreserving.ae (turn_given X (plane p)),
    turn_preserving.quasiMeasurePreserving.ae (wave_ae p X)] with σ h₁ h₂
  exact h₁.trans h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
