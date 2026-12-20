module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Permutation
public import MaximalCorrelation.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Removal.Reindex

/-! Reflection of a Gibbs law across a bond plane, ising-ii/lateral.md,
line 30, and os/vector/surface.md, lines 78–88. Conjugate the first-axis
resampling identity by a coordinate permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open PhaseDiagram.Quenched
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def mirror (k : Fin 3) (σ : SpinConfiguration N) : SpinConfiguration N :=
  σ ∘ axisReflection k 1

theorem continuous_mirror (k : Fin 3) : Continuous (mirror (N := N) k) :=
  continuous_pi fun x => continuous_apply (axisReflection k 1 x)

def reflected (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  μ.map (mirror k)

theorem integral_reflected (k : Fin 3) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂(reflected k μ).toMeasure) = ∫ σ, F (mirror k σ) ∂μ.toMeasure :=
  integral_map (continuous_mirror k).measurable.aemeasurable hF.aestronglyMeasurable

private theorem gibbs_first (hg : IsGibbsState β μ) :
    IsGibbsState β (μ.map (Removal.mirror N)) := by
  rw [isGibbsState_iff]
  intro Λ S F
  let G : C(Pattern N (Removal.reflected S), ℝ) :=
    ⟨fun η => F (η ∘ Removal.reflectIndex S),
      F.continuous.comp (continuous_pi fun i => continuous_apply (Removal.reflectIndex S i))⟩
  have hm := (Removal.mirror N).continuous.measurable.aemeasurable (μ := μ.toMeasure)
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm (observe F).continuous.aestronglyMeasurable,
    integral_map hm (continuous_resample β Λ (observe F)).aestronglyMeasurable]
  simp only [Removal.resample_mirror]
  exact hg (Removal.reflected Λ) (Removal.reflected S) G

private theorem mirror_conjugate (e : Equiv.Perm (Fin 3)) (σ : SpinConfiguration N) :
    permSpins e.symm (Removal.mirror N (permSpins e σ)) = mirror (e 0) σ := by
  funext x
  change σ (permSite e (Layer.reflectSite (permSite e.symm x))) = σ (axisReflection (e 0) 1 x)
  apply congrArg σ
  funext i
  simp only [permSite, Layer.reflectSite, e.symm_apply_eq, Equiv.symm_symm,
    Equiv.apply_symm_apply, axisReflection, Function.update_apply]

theorem gibbs_reflected (hg : IsGibbsState β μ) (k : Fin 3) : IsGibbsState β (reflected k μ) := by
  let e := Equiv.swap (0 : Fin 3) k
  have he : e 0 = k := Equiv.swap_apply_left _ _
  have h : permLaw e.symm ((permLaw e μ).map (Removal.mirror N)) = reflected k μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [permLaw, reflected, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_permSpins e.symm).measurable
      (Removal.mirror N).continuous.measurable,
      Measure.map_map ((continuous_permSpins e.symm).comp (Removal.mirror N).continuous).measurable
        (continuous_permSpins e).measurable]
    exact congrArg (fun f => μ.toMeasure.map f) (funext fun σ => (mirror_conjugate e σ).trans
      (congrArg (fun j => mirror j σ) he))
  rw [← h]
  exact gibbs_permLaw (gibbs_first (gibbs_permLaw hg e)) e.symm

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
end
