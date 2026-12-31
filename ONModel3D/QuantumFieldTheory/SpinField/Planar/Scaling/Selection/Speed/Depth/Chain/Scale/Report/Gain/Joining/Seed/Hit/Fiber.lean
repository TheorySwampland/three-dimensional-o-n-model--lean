module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Project conditional distributions through a retained record.
An invariant update preserving the record leaves the projected
conditional laws unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : X → Y} {f : X → Z}

theorem fiber {K : Kernel Y X} [IsMarkovKernel K]
    (hd : Measurable d) (hf : Measurable f)
    (he : K ∘ₘ ν = μ) (hs : ∀ᵐ y ∂ν, ∀ᵐ x ∂K y, d x = y) :
    μ.map (fun x => (d x,f x)) = ν ⊗ₘ K.map f := by
  refine Measure.ext_prod fun {s t} hS hT => ?_
  let g (x : X) := (d x,f x)
  have hm : Measurable g := hd.prodMk hf
  rw [Measure.map_apply hm (hS.prod hT),Measure.compProd_apply_prod hS hT,
    ← lintegral_indicator hS,← he]
  refine (Measure.bind_apply (hm (hS.prod hT)) K.aemeasurable).trans (lintegral_congr_ae ?_)
  filter_upwards [hs] with y hy
  by_cases h : y ∈ s
  · rw [Set.indicator_of_mem h,Kernel.map_apply' _ hf _ hT]
    exact measure_congr (hy.mono fun x hx => by simp [g,hx,h])
  rw [Set.indicator_of_notMem h,← measure_empty (μ := K y)]
  exact measure_congr (hy.mono fun x hx => by simp [g,hx,h])

variable [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]

theorem fixed (μ : Measure X) [IsProbabilityMeasure μ] (hd : Measurable d) :
    ∀ᵐ y ∂μ.map d, ∀ᵐ x ∂condDistrib id d μ y, d x = y := by
  refine Measure.ae_ae_of_ae_compProd (p := fun q => d q.2 = q.1) ?_
  rw [compProd_map_condDistrib hd.aemeasurable measurable_id.aemeasurable]
  exact (ae_map_iff (hd.prodMk measurable_id).aemeasurable
    (measurableSet_eq_fun (hd.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ => rfl)

variable {P : Kernel X X} [IsMarkovKernel P]

theorem updated (hd : Measurable d) (hf : Measurable f) (hp : P ∘ₘ μ = μ)
    (hs : ∀ x, ∀ᵐ z ∂P x, d z = d x) :
    μ.map (fun x => (d x,f x)) = μ.map d ⊗ₘ (P ∘ₖ condDistrib id d μ).map f := by
  refine fiber hd hf ?_ ?_
  · rw [← Measure.comp_assoc,condDistrib_comp_map hd.aemeasurable measurable_id.aemeasurable,
      Measure.map_id,hp]
  filter_upwards [fixed μ hd] with y hy
  refine Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun hd measurable_const) ?_
  exact hy.mono fun x hx => (hs x).mono fun z hz => hz.trans hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit
end
