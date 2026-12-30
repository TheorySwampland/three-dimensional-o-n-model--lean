module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Reference
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Direction

/-! Use the second coordinate for the thermal mirror and the third for
the forecasts. Swapping the axes preserves both the support and the price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Stress.Fixed (integral_signedPermutation signedPermutation_mem_box)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open Stiffness.Markov (given integral_mirror_mul reindex lower)
open Positive.Transfer (plane atPlane preserving)
open Mixing (borel bounded_square at_borel)
open CenterPlane (measurable_observed)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p r : ℕ} {X Y : Observable}

noncomputable def exchange (X : Observable) : Observable := Mirror.turn X

theorem exchange_bounded (hx : IsBoundedObservable X) : IsBoundedObservable (exchange X) :=
  hx.reindex _

theorem exchange_support (hx : DependsOn X (box r : Set Site)) :
    DependsOn (exchange X) (box r : Set Site) :=
  fun _ _ he => hx fun _ hu => he _ (signedPermutation_mem_box (Equiv.swap 1 2) (fun _ => true) hu)

theorem exchange_prediction (X : Observable) (p : ℕ) : prediction (exchange X) p = prediction X p :=
  Mirror.turn_prediction X p

theorem exchange_scalar (hx : Stress.Fixed.IsScalarProbe X) : Stress.Fixed.IsScalarProbe (exchange X) := by
  obtain ⟨r,hr⟩ := hx.supported
  exact ⟨exchange_bounded hx.bounded,⟨r,exchange_support hr⟩,
    fun O σ τ he => hx.orthogonal O _ _ (fun x => he (Mirror.swap x))⟩

theorem exchange_integral (hν : IsFreeBoundaryState betaChi ν) (hx : IsBoundedObservable X) :
    (∫ σ, exchange X σ ∂vacuum) = ∫ σ, X σ ∂ν.toMeasure := by
  have hh := integral_signedPermutation (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap 1 2) (fun _ => true) hx.1
  rw [free_unique hν NonGaussian.Threshold.free_at_chi] at hh ⊢
  exact hh

theorem inner_borel (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (p : ℕ) :
    ⟪borel p X,borel p Y⟫_ℝ =
      ∫ σ, given Positive.Transfer.law (plane p) Y σ * given Positive.Transfer.law (plane p) X σ ∂vacuum := by
  have hm : MeasurableEmbedding (reindex (N := 2) (Positive.Transfer.move p)) :=
    (reindex (Positive.Transfer.move p)).continuous.measurableEmbedding
      (Function.LeftInverse.injective (Stiffness.Markov.reindex_symm _))
  rw [L2.inner_def,← (preserving p).integral_comp hm]
  refine integral_congr_ae ?_
  filter_upwards [at_borel hx p,at_borel hy p] with σ h₁ h₂
  change ⟪atPlane p (borel p X) σ,atPlane p (borel p Y) σ⟫_ℝ = _
  rw [Real.inner_apply,h₁,h₂,mul_comm]

theorem pairing_borel (hν : IsFreeBoundaryState betaChi ν)
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y)
    (hs : DependsOn X (box (10*p) : Set Site)) (ht : DependsOn Y (box (10*p) : Set Site)) :
    Mirror.pairing ν p X Y =
      ⟪borel (10*p) (exchange X),borel (10*p) (exchange Y)⟫_ℝ := by
  let k : ℤ := 2 * ((10*p : ℕ) : ℤ)
  have he := integral_signedPermutation (NonGaussian.Threshold.reflected hν).1.cubic
    (Equiv.swap 1 2) (fun _ => true) (hx.mul (hy.reindex (axisReflection 1 k))).1
  have hb : (∫ σ, exchange X σ * exchange Y (σ ∘ axisReflection 2 k) ∂ν.toMeasure) = Mirror.pairing ν p X Y := by
    simp only [exchange,Mirror.turn,Mirror.flip]
    exact he
  have hav {F : Observable} (hF : DependsOn F (box (10*p) : Set Site)) :
      DependsOn (exchange F) (lower 2 (↑(10*p : ℕ))) :=
    (exchange_support hF).mono fun _ h => ((PhaseDiagram.Pressure.box_mem_iff _ _).mp h 2).2
  rw [← hb,free_unique hν NonGaussian.Threshold.free_at_chi,inner_borel (exchange_bounded hx) (exchange_bounded hy)]
  refine Eq.trans ?_ (integral_mirror_mul NonGaussian.Threshold.betaChi_pos Positive.Transfer.phase
    (bounded_square (exchange_bounded hy)) (measurable_observed (exchange_bounded hy).1 (hav ht)).stronglyMeasurable
    (bounded_square (exchange_bounded hx)) (measurable_observed (exchange_bounded hx).1 (hav hs)).stronglyMeasurable)
  exact integral_congr_ae (.of_forall fun _ => mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
