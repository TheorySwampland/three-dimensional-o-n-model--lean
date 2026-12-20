module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

/-! The entropy cost of one interior block, keeping only a finite window
of exterior information. The two joint measures in this comparison have
the same exterior marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

/-- Conditional relative entropy represented by joint laws. The first
coordinate records the exterior and the second the interior. -/
def localKL (P : Measure (W × Y)) (K : Kernel W Y) : ℝ≥0∞ :=
  klDiv P (P.fst ⊗ₘ K)

theorem localKL_eq_zero_iff (P : Measure (W × Y)) [IsFiniteMeasure P]
    (K : Kernel W Y) [IsMarkovKernel K] :
    localKL P K = 0 ↔ P = P.fst ⊗ₘ K :=
  klDiv_eq_zero_iff

/-- Projecting the exterior preserves a reference kernel that depends
only on the retained variables. -/
theorem project_kernel (P : Measure X) [IsFiniteMeasure P] (K : Kernel W Y)
    [IsMarkovKernel K] {g : X → W} (hg : Measurable g) :
    (P ⊗ₘ K.comap g hg).map (Prod.map g id) = P.map g ⊗ₘ K := by
  have hm : Measurable (Prod.map g (id : Y → Y)) := hg.prodMap measurable_id
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  rfl

variable [StandardBorelSpace Y] [Nonempty Y]

theorem localKL_eq_zero_iff_condKernel (P : Measure (W × Y)) [IsFiniteMeasure P]
    (K : Kernel W Y) [IsMarkovKernel K] :
    localKL P K = 0 ↔ P.condKernel =ᵐ[P.fst] K := by
  rw [localKL_eq_zero_iff]
  constructor
  · exact fun h => Filter.EventuallyEq.symm (eq_condKernel_of_measure_eq_compProd K h)
  · intro h
    exact (P.disintegrate P.condKernel).symm.trans (Measure.compProd_congr h)

/-- The chain rule keeps the whole exterior contribution. Data processing
allows discarding exterior variables from the conditional term, provided
that the retained window determines the reference kernel. -/
theorem klDiv_add_localKL_le (P : Measure (X × Y)) [IsFiniteMeasure P] (Q : Measure X)
    [IsFiniteMeasure Q] (K : Kernel W Y) [IsMarkovKernel K] {g : X → W} (hg : Measurable g) :
    klDiv P.fst Q + localKL (P.map (Prod.map g id)) K ≤ klDiv P (Q ⊗ₘ K.comap g hg) := by
  have hm : Measurable (Prod.map g (id : Y → Y)) := hg.prodMap measurable_id
  have hf : (P.map (Prod.map g id)).fst = P.fst.map g := by
    unfold Measure.fst
    rw [Measure.map_map measurable_fst hm,Measure.map_map hg measurable_fst]
    rfl
  have he := klDiv_compProd_eq_add P.fst Q P.condKernel (K.comap g hg)
  rw [Measure.disintegrate] at he
  rw [he,localKL,hf,← project_kernel P.fst K hg]
  exact add_le_add le_rfl (klDiv_map_le _ _ hm)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
