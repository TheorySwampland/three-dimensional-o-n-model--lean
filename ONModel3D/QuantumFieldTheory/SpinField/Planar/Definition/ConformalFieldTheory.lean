module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Four
public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Distribution

/-!
# The conformal scaling limit of the critical XY magnetization

The variance normalization in X1462 fixes the field up to a change of
units. Here the two-point coefficient is one for each real component.
The law, its moment distributions, their kernels and the Wightman
distributions are specified once, including in the stress tensor problem.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open QFTInfra.OsterwalderSchraderAxiom
open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory
open scoped Topology

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (μ : FieldLaw 2) (M : MomentFamily 2)
    (W : JointDistribution 2 (Fin 2)) (K : Kernel 2) (Δ : ℝ)

/-- The moment densities of the magnetization field recover products of arbitrarily overlapping
compactly supported tests. The values assigned on diagonals play no role. -/
def RepresentsCompactMoments (μ : FieldLaw 2) (K : Kernel 2) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) →
    let density := fun x : Config 2 n => K n l x * ∏ i, f i (x i)
    Integrable density ∧
      mixedMoment μ (fun i => componentTest (l i) (f i)) = ∫ x, density x

/-- A non-Gaussian conformal scaling limit with joint OS and Wightman
reconstruction. Spacetime transformations act on both spin components
as scalars of dimension Δ. Internal O(2) acts on the components. -/
structure IsConformalScalingLimit : Prop where
  convergence : HasFieldLimit atBot (law ν S z) μ
  nondegenerate : IsNondegenerate μ
  nonGaussian : HasNonGaussianMarginal μ
  reconstruction : Reconstructs μ M W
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
structure ClassifiesScalingLimits : Prop where
  classification : ClassifiesNonzeroLimits ν z (fun a σ => (z a).val • S a σ) μ W
  moments : ∀ (w : Spacing → Spacing) (a : ℕ → Spacing) (η : FieldLaw 2), Vanishing a →
    Tendsto (fun j => law ν S w (a j)) atTop (𝓝 η) →
    η.toMeasure ≠ Measure.dirac (0 : Field 2) →
    HasFieldLimit atTop (fun j => law ν S w (a j)) η
  dimension : ∀ η, IsCompetingLimit ν S η → ∀ d : ℝ, Scales η d ↔ d = Δ

variable {ν S z μ M W K Δ}

/-- A nonzero test witnesses nondegeneracy. This gives the hypothesis of
the earlier full-limit criterion for any such choice of test. -/
theorem IsConformalScalingLimit.has_full_limit
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (p : RealTest) (hp : p ≠ 0) :
    HasFullLimit ν S := by
  refine ⟨z, μ, h.convergence.1, ?_⟩
  intro hz
  have hpos := h.nondegenerate.2 0 p hp
  rw [hz] at hpos
  simp at hpos

/-- The fourth-order kernel here is the restriction of the full family
used in reconstruction, as required by the four-point criterion. -/
theorem IsConformalScalingLimit.all_orders
    (h : IsConformalScalingLimit ν S z μ M W K Δ) :
    Stress.AllOrders μ (K 4) Δ :=
  ⟨h.covariance, h.dilation, h.internal, M, K, h.reconstruction.1,
    h.separated, h.primary, h.normalization, fun _ _ _ => rfl, h.moments⟩

/-- The common witnesses specialize to the conformal limit in the
inversion criterion, which allows the endpoint Δ = 3/4. -/
theorem IsConformalScalingLimit.has_conformal_limit
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (u : ClassifiesScalingLimits ν S z μ W Δ) :
    Scaling.FirstZero.HasConformalLimit ν S Δ :=
  ⟨h.lower, h.upper.le, z, μ, M, W, K, h.convergence, h.nondegenerate,
    h.nonGaussian, h.twoPoint, h.connected, h.reconstruction, h.cumulant, h.dilation,
    h.internal, h.separated, h.analytic, h.primary, h.normalization,
    u.classification, u.dimension⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
