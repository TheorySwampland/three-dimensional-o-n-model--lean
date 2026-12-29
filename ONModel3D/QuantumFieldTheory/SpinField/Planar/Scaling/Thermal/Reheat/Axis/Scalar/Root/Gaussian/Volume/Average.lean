module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume
import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMoment

/-! The finite-volume law is invariant under internal spin rotations
when tested by observables supported in the volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.Mesh

theorem integral_rotate (β : ℝ) (Λ : Finset Site) {X : Observable}
    (hX : Measurable X) (hx : DependsOn X (Λ : Set Site))
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    (∫ σ, X (rotateConfig O σ) ∂(XY.freeLaw β Λ).toMeasure) =
      ∫ σ, X σ ∂(XY.freeLaw β Λ).toMeasure := by
  let τ := XY.aligned
  have hf (η : Pattern 2 Λ) :
      X (rotateConfig O (fillRegion Λ τ η)) =
        X (fillRegion Λ τ (rotatePattern O Λ η)) := by
    rw [← rotate_fill]
    apply hx
    intro x hx'
    simp only [fillRegion,dite_eq_left (show x ∈ Λ from hx')]
  have hm : Measurable (fun σ => X (rotateConfig O σ)) := hX.comp (rotateConfig O).measurable
  rw [XY.freeLaw,volumeLaw,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw,integral_patternLaw]
  have he := rotate_expectation O β Λ 0 (fun η => X (fillRegion Λ τ η))
  have h0 : O ∘ (0 : Site → SpinSpace 2) = 0 := by ext x; simp
  rw [h0] at he
  exact (congrArg (finiteExpectation β Λ 0) (funext hf)).trans he.symm

theorem internal_moment (β : ℝ) (Λ : Finset Site) {p : ℕ} (hp : 1 ≤ p)
    {X : Observable} (hX : Continuous X) (hx : DependsOn X (Λ : Set Site)) :
    MemLp (internalAverage X) p (XY.freeLaw β Λ).toMeasure ∧
      lpNorm (internalAverage X) p (XY.freeLaw β Λ).toMeasure ≤
        lpNorm X p (XY.freeLaw β Λ).toMeasure := by
  let ν := XY.freeLaw β Λ
  let F (g : SpinGroup 2) (σ : SpinConfiguration 2) := X (rotateConfig (spinAction g) σ)
  have hF : Measurable (fun x : SpinGroup 2 × SpinConfiguration 2 => F x.1 x.2) :=
    hX.measurable.comp (continuous_group_config 2).measurable
  have hn : (p : ENNReal) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have ht : (p : ENNReal) ≠ ⊤ := by simp
  have hb (g : SpinGroup 2) : MemLp (F g) p ν.toMeasure ∧
      lpNorm (F g) p ν.toMeasure ≤ lpNorm X p ν.toMeasure := by
    have hf : Continuous (F g) := hX.comp (rotateConfig (spinAction g)).continuous
    refine ⟨hf.memLp_of_hasCompactSupport (.of_compactSpace _),le_of_eq ?_⟩
    have hloc : DependsOn (fun σ => ‖X σ‖ ^ p) (Λ : Set Site) :=
      fun _ _ h => congrArg (fun u : ℝ => ‖u‖ ^ p) (hx h)
    rw [lpNorm_eq_integral_norm_rpow_toReal hn ht hf.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hn ht hX.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast,Real.rpow_natCast]
    exact congrArg (fun u : ℝ => u ^ (p:ℝ)⁻¹)
      (integral_rotate β Λ (hX.norm.pow p).measurable hloc (spinAction g))
  obtain ⟨hj,hj'⟩ := Grid.joint_moment (μ := ν) (π := (uniformGroup 2).toMeasure)
    (F := F) hp lpNorm_nonneg hF hb
  obtain ⟨hm,hℓ⟩ := Stress.Fixed.Construction.Response.Root.mean_le (μ := ν)
    (F := F) (uniformGroup 2) hp hF hj
  exact ⟨hm,hℓ.trans hj'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
