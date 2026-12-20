module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Stabilizer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral

/-! Haar averaging of a spin vector and the unit sphere integral for
the single-site moments in continuity/cone-source.md, lines 48–55. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory PhaseDiagram PhaseDiagram.Length
open scoped InnerProductSpace

variable {N : ℕ+}

theorem integral_spinAction_apply (F : SpinSpace N → ℂ)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (x : SpinSpace N) :
    (∫ g : SpinGroup N, F (spinAction g (U x)) ∂(uniformGroup N).toMeasure) =
      ∫ g : SpinGroup N, F (spinAction g x) ∂(uniformGroup N).toMeasure := by
  let h : SpinGroup N := (Unitary.linearIsometryEquiv.symm U)⁻¹
  have he : spinAction h = U := by simp [spinAction, h]
  simpa only [spinAction_mul_apply, he] using integral_mul_left_eq_self
    (μ := (uniformGroup N).toMeasure) (fun g => F (spinAction g x)) h

theorem integral_spinAction_pole (F : SpinSpace N → ℂ) (hF : Continuous F) (i : Fin N) :
    (∫ g : SpinGroup N, F (spinAction g (pole i)) ∂(uniformGroup N).toMeasure) =
      ∫ σ : Spin N, F σ.val ∂sphereLaw N := by
  have hσ (σ : Spin N) :
      (∫ g : SpinGroup N, F (spinAction g σ.val) ∂(uniformGroup N).toMeasure) =
        ∫ g : SpinGroup N, F (spinAction g (pole i)) ∂(uniformGroup N).toMeasure := by
    let U := (ℝ ∙ (pole i - σ.val))ᗮ.reflection
    have hU : U (pole i) = σ.val :=
      Submodule.reflection_sub ((norm_pole i).trans (norm_eq_of_mem_sphere σ).symm)
    simpa only [hU] using integral_spinAction_apply F U (pole i)
  have hg (g : SpinGroup N) :
      (∫ σ : Spin N, F (spinAction g σ.val) ∂sphereLaw N) =
        ∫ σ : Spin N, F σ.val ∂sphereLaw N :=
    (rotateSpin_measurePreserving (spinAction g)).integral_comp
      (rotateSpin (spinAction g)).measurableEmbedding (fun σ => F σ.val)
  let f (σ : Spin N) (g : SpinGroup N) := F (spinAction g σ.val)
  have hc : Continuous f.uncurry :=
    hF.comp ((continuous_spinAction_apply N).comp
      (continuous_snd.prodMk (continuous_subtypeVal.comp continuous_fst)))
  have he := integral_integral_swap (μ := sphereLaw N) (ν := (uniformGroup N).toMeasure)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  simpa only [f, hσ, hg, integral_const, probReal_univ, one_smul] using he

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
