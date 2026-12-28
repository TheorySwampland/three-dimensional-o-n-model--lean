module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Chain
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Conditional information measures the loss from retaining a statistic of the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL project_kernel)

variable {X Z Y W : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace Y] [Nonempty Y]

variable (M : Measure (X × Y)) [IsFiniteMeasure M]
    {z : X → Z} (hz : Measurable z)

def excess : ℝ≥0∞ :=
  localKL M (((M.map (Prod.map z id)).condKernel).comap z hz)

include hz in
omit [StandardBorelSpace Y] [Nonempty Y] [IsFiniteMeasure M] in
theorem fst_pair :
    (M.map (Prod.map z id)).fst = M.fst.map z := by
  rw [Measure.fst,Measure.map_map measurable_fst (hz.prodMap measurable_id),
    Measure.fst,Measure.map_map hz measurable_fst]
  rfl

theorem excess_eq (k : Kernel Z Y) [IsMarkovKernel k]
    (h : M.map (Prod.map z id) = M.fst.map z ⊗ₘ k) :
    excess M hz = localKL M (k.comap z hz) := by
  have ht := h
  rw [← fst_pair M hz] at ht
  have he := eq_condKernel_of_measure_eq_compProd k ht
  rw [fst_pair M hz] at he
  refine congrArg (klDiv M) (Measure.compProd_congr ?_)
  filter_upwards [ae_of_ae_map hz.aemeasurable he] with x hx
  exact hx.symm

theorem excess_sample (μ : Measure W) [IsFiniteMeasure μ] {x : W → X} {y : W → Y}
    (hx : Measurable x) (hy : Measurable y) :
    excess (μ.map (fun p => (x p,y p))) hz =
      localKL (μ.map (fun p => (x p,y p))) ((condDistrib y (z ∘ x) μ).comap z hz) := by
  apply excess_eq
  rw [Measure.fst_map_prodMk hx hy,Measure.map_map hz hx,
    compProd_map_condDistrib (hz.comp hx).aemeasurable hy.aemeasurable,
    Measure.map_map (hz.prodMap measurable_id) (hx.prodMk hy)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
