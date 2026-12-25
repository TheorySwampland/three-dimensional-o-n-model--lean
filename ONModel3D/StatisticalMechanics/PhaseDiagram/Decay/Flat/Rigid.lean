module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Extract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Rigidity
import NonGaussianQFT.GaussianMoment

/-! The two alternatives of a scaling limit in large-charge/exponent.md. The
variance of a window grows at most like the fifth power of the scale. If it does
so between two octaves, the limit is the massless Gaussian field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.NonGaussian (Mesh.Input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (fourth_moment_eq_of_gaussianLaw)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {m : ℕ → ℕ}
  {μ : FieldLaw N} {S : MomentFamily N}

private theorem integral_plateau_ne_zero : (∫ x, plateau x) ≠ 0 :=
  (plateau.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    plateauBump.hasCompactSupport plateau_nonneg
    (x := 0) (by rw [plateau_one (by simp)]; exact one_ne_zero)).ne'

variable (hi : Mesh.Input ν) (h₀ : magnetization ν = 0)
  (hX : Tendsto (susceptibility ν) atTop atTop) (hm : Tendsto m atTop atTop)
  (hl : HasFieldLimit atTop (fun k => ν.map
    (latticeField (varianceUnit ν hi.positive.twoPoint_nonneg) (mesh (m k)))) μ)
  (hs : RepresentsMoments μ S) (ho : IsOSMultiplet S)

include hi h₀ hX hm hl hs ho

theorem variance_wide_le :
    (∫ ω, (ω (componentTest 0 wide)) ^ 2 ∂μ.toMeasure) ≤
      32 * ∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure := by
  obtain ⟨_, _, hp⟩ := (scaled_limit hi h₀ hm hl).exists_profile
    (factor_small hi.positive.twoPoint_nonneg hX hm) (EuclideanSpace.single 0 1)
  exact hp.dilate_le (rotational_variance hi.symmetric hl hs ho 0 _)
    plateauBump.hasCompactSupport wide_apply

variable (he : 32 * (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure) ≤
  ∫ ω, (ω (componentTest 0 wide)) ^ 2 ∂μ.toMeasure)

include he

/-- One coefficient serves every internal direction. -/
theorem newton_of_flat :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (b : SpinSpace N) (u v : RealTest), HasCompactSupport (⇑u) →
      HasCompactSupport (⇑v) →
      (∫ ω, ω (OrderedPhase.directionTest b u) * ω (OrderedPhase.directionTest b v) ∂μ.toMeasure) =
        ‖b‖ ^ 2 * (c * OrderedPhase.newtonPair u v) := by
  have h := scaled_limit hi h₀ hm hl
  obtain ⟨_, _, hp⟩ := h.exists_profile
    (factor_small hi.positive.twoPoint_nonneg hX hm) (EuclideanSpace.single 0 1)
  obtain ⟨c, hc, hn⟩ := hp.newton_of_flat (rotational_variance hi.symmetric hl hs ho 0 _)
    (fun n g => (h.limit.2 n g).1) plateauBump.hasCompactSupport integral_plateau_ne_zero
    wide_apply he
  refine ⟨c, hc, fun b u v hu hv => ?_⟩
  rw [pair_direction hi.symmetric hl 0 b u v]
  exact congrArg (_ * ·) (hn u v hu hv)

theorem gaussian_of_flat (f : SpinTest N) :
    IsGaussian (μ.toMeasure.map (fun ω => ω f)) := by
  obtain ⟨c, hc, hn⟩ := newton_of_flat hi h₀ hX hm hl hs ho he
  refine (scaled_limit hi h₀ hm hl).isGaussian hi.symmetric hi.positive hi.pressure hs
    (fun b => ⟨‖b‖ ^ 2 * c, by positivity, fun u v hu hv => ?_⟩) f
  rw [hn b u v hu hv, mul_assoc]

theorem fourth_of_flat (hd : IsNondegenerate μ) :
    (∫ ω, (ω (componentTest 0 plateau)) ^ 4 ∂μ.toMeasure) =
      3 * (∫ ω, (ω (componentTest 0 plateau)) ^ 2 ∂μ.toMeasure) ^ 2 := by
  have hx : Measurable (fun ω : QuantumFieldTheory.SpinField.Field N =>
      ω (componentTest 0 plateau)) := (continuous_eval_const _).measurable
  exact fourth_moment_eq_of_gaussianLaw ⟨hx.aemeasurable, IsGaussian.eq_gaussianReal _
    (gaussian_of_flat hi h₀ hX hm hl hs ho he _)⟩ (hd.1 _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat
