module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Shift
public import ONModel3D.StatisticalMechanics.Specification
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! Two independent conditional draws over an exterior record, with
the second record shifted by the given lattice displacement. We use the
ambient Borel space as the domain of the conditional kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open ProbabilityTheory

variable {N : ℕ+} (μ : ProbabilityMeasure (SpinConfiguration N))

def draw : Kernel (SpinConfiguration N) (SpinConfiguration N) :=
  (condExpKernel μ.toMeasure (exterior N)).comap id (measurable_id'' (exterior_le N))

instance : IsMarkovKernel (draw μ) := by unfold draw; infer_instance

def twoDraws (v : Site) : Kernel (SpinConfiguration N) (Layer.Pair N) :=
  draw μ ×ₖ (draw μ).comap (shift v) (continuous_shift v).measurable

instance (v : Site) : IsMarkovKernel (twoDraws μ v) := by unfold twoDraws; infer_instance

def law (v : Site) : ProbabilityMeasure (Layer.Pair N) :=
  ⟨twoDraws μ v ∘ₘ μ.toMeasure,inferInstance⟩

theorem P_draw (F : C(SpinConfiguration N,ℝ)) :
    P μ F =ᵐ[μ.toMeasure] fun σ => ∫ τ, F τ ∂draw μ σ :=
  condExp_ae_eq_integral_condExpKernel (exterior_le N)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem law_integral (v : Site) (F : C(Layer.Pair N,ℝ)) :
    (∫ p, F p ∂(law μ v).toMeasure) =
      ∫ σ, ∫ p, F p ∂(twoDraws μ v σ) ∂μ.toMeasure := by
  change (∫ p, F p ∂(twoDraws μ v ∘ₘ μ.toMeasure)) = _
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

variable {μ}

theorem law_product (ht : IsTranslationInvariant μ) (v : Site)
    (F G : C(SpinConfiguration N,ℝ)) :
    (∫ p, F p.1 * G p.2 ∂(law μ v).toMeasure) =
      ∫ σ, P μ F σ * P μ G (shift v σ) ∂μ.toMeasure := by
  let H : C(Layer.Pair N,ℝ) := ⟨fun p => F p.1 * G p.2,
    (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)⟩
  apply (law_integral μ v H).trans
  have hv : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
  apply integral_congr_ae
  filter_upwards [P_draw μ F,hv.quasiMeasurePreserving.tendsto_ae.eventually
    (P_draw μ G)] with σ hF hG
  rw [hF,hG,twoDraws,Kernel.prod_apply,Kernel.comap_apply]
  exact integral_prod_mul F G

theorem law_stationary (ht : IsTranslationInvariant μ) (v : Site) :
    Layer.Stationary (law μ v) := by
  intro u
  have hc : Continuous (Layer.translatePair (N := N) u) :=
    ((continuous_shift _).comp continuous_fst).prodMk ((continuous_shift _).comp continuous_snd)
  refine ⟨hc.measurable,?_⟩
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  let F := f.toContinuousMap
  let G := g.toContinuousMap
  have hm : Continuous (fun p : Layer.Pair N => F p.1 * G p.2) :=
    (F.continuous.comp continuous_fst).mul (G.continuous.comp continuous_snd)
  apply (integral_map (μ := (law μ v).toMeasure)
    hc.measurable.aemeasurable hm.aestronglyMeasurable).trans
  change (∫ p, translate u F p.1 * translate u G p.2 ∂(law μ v).toMeasure) =
    ∫ p, F p.1 * G p.2 ∂(law μ v).toMeasure
  rw [law_product ht,law_product ht]
  have hu : MeasurePreserving (shift u) μ.toMeasure μ.toMeasure := ht u
  have hv : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
  rw [← hu.integral_comp (shift_embedding N u) (fun σ => P μ F σ * P μ G (shift v σ))]
  apply integral_congr_ae
  filter_upwards [P_shift ht u F,hv.quasiMeasurePreserving.tendsto_ae.eventually
    (P_shift ht u G)] with σ hF hG
  rw [hF,hG,Function.comp_apply,Function.comp_apply,shift_commute u v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
