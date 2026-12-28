module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Compatibility
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory

/-! The conformal limit and its classification in the joint-distribution
interface. The conversion keeps the state, the field, and both families
of distributions fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Joint

open QFTInfra.Field.CorrelationFunction
open Critical Critical.Interaction NonGaussian Scaling MeasureTheory
open Filter
open scoped Topology

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)

/-- A non-Gaussian conformal scaling limit with joint OS and Wightman
reconstruction. Spacetime transformations act on both spin components
as scalars of dimension Δ. Internal O(2) acts on the components. -/
structure Limit : Prop where
  convergence : HasFieldLimit atBot (law ν S z) μ
  nondegenerate : IsNondegenerate μ
  nonGaussian : HasNonGaussianMarginal μ
  reconstruction : Critical.Multiplet.Reconstructs μ M W
  twoPoint : HasNonzeroTwoPoint (N := 2) W
  connected : HasNonzeroTruncatedFourPoint W
  cumulant : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest,
    IsQuartet f → fourthCumulant μ e f < 0
  lower : 1 / 2 < Δ
  upper : Δ < 3 / 4
  dilation : Scales μ Δ
  internal : OrthogonalLaw μ
  covariance : Stress.ConformalLaw μ Δ
  normalized : Stress.UnitCovariance μ Δ
  separated : RepresentsSeparated M K
  analytic : ∀ n l x, Function.Injective x → AnalyticAt ℝ (K n l) x
  primary : Conformal K Δ
  normalization : UnitTwoPoint K Δ
  moments : RepresentsCompactMoments μ K

/-- For every nonzero weak limit in another positive normalization,
the ratio of normalizations has a unique positive limit. All mixed
moments converge along the original sequence. The scaling dimension
and the rescaling of all Wightman functions use that same law. -/
structure Classification : Prop where
  classification : Critical.Multiplet.ClassifiesNonzeroLimits ν z (fun a σ => (z a).val • S a σ) μ W
  moments : ∀ (w : Spacing → Spacing) (a : ℕ → Spacing) (η : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η) →
    η.toMeasure ≠ Measure.dirac (0 : Field 2) →
    HasFieldLimit atTop (fun j => law ν S w (a j)) η
  dimension : ∀ η, IsCompetingLimit ν S η → ∀ d : ℝ, Scales η d ↔ d = Δ

variable {ν S z μ M W K Δ}

theorem Limit.legacy (h : Limit ν S z μ M W K Δ) :
    IsConformalScalingLimit ν S z μ M W K Δ :=
  ⟨h.convergence,h.nondegenerate,h.nonGaussian,
    (reconstructs_iff_legacy μ M W).mp h.reconstruction,h.twoPoint,h.connected,h.cumulant,
    h.lower,h.upper,h.dilation,h.internal,h.covariance,h.normalized,h.separated,h.analytic,
    h.primary,h.normalization,h.moments⟩

theorem Limit.of_legacy (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Limit ν S z μ M W K Δ :=
  ⟨h.convergence,h.nondegenerate,h.nonGaussian,
    (reconstructs_iff_legacy μ M W).mpr h.reconstruction,h.twoPoint,h.connected,h.cumulant,
    h.lower,h.upper,h.dilation,h.internal,h.covariance,h.normalized,h.separated,h.analytic,
    h.primary,h.normalization,h.moments⟩

theorem Classification.legacy (h : Classification ν S z μ W Δ) :
    ClassifiesScalingLimits ν S z μ W Δ :=
  ⟨(classification_iff_legacy ν z _ μ W).mp h.classification,h.moments,h.dimension⟩

theorem Classification.of_legacy (h : ClassifiesScalingLimits ν S z μ W Δ) :
    Classification ν S z μ W Δ :=
  ⟨(classification_iff_legacy ν z _ μ W).mpr h.classification,h.moments,h.dimension⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Joint
end
