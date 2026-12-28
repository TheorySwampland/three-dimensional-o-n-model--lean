module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Permutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Local.Law

/-! Conditional information between two true fields given exact pins and a noisy table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics Critical NonGaussian Posterior
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)

local instance : Nonempty (Spin 2) := ⟨exterior 0 0⟩

section
variable {Z X Y T : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace T] [StandardBorelSpace Y] [Nonempty Y]

theorem excess_congr {M N : Measure (X × Y)} [IsFiniteMeasure M] [IsFiniteMeasure N]
    {f : X → Z} (hf : Measurable f) (he : M = N) : excess M hf = excess N hf := by
  subst N
  rfl

theorem map_excess_le [StandardBorelSpace T] [Nonempty T] (M : Measure (X × Y))
    [IsFiniteMeasure M] {f : X → T} {u : T → Z} (hf : Measurable f) (hu : Measurable u) :
    excess (M.map (Prod.map f id)) hu ≤ excess M (hu.comp hf) := by
  let k := (M.map (Prod.map (u ∘ f) id)).condKernel
  refine (excess_min _ hu k).trans ((marginal_le _ (M.fst.map f) _).trans ?_)
  rw [← StatisticalMechanics.PhaseDiagram.XY.Current.project_kernel M.fst _ hf]
  exact klDiv_map_le M _ (hf.prodMap measurable_id)

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]
    (M : Measure ((Z × X) × Y)) [IsFiniteMeasure M]

private theorem switched :
    excess (M.map switch) measurable_fst ≤ excess M measurable_fst := by
  let k := M.fst.condKernel
  let l := (M.map (Prod.map Prod.fst id)).condKernel
  refine (excess_min _ measurable_fst k).trans
    ((marginal_le _ (M.fst.fst ⊗ₘ l) _).trans ?_)
  rw [← switch_product,show M.fst.fst ⊗ₘ k = M.fst from Measure.disintegrate _ _]
  exact klDiv_map_le M _ measurable_switch

theorem switch_excess :
    excess (M.map switch) measurable_fst = excess M measurable_fst := by
  apply le_antisymm (switched M)
  have he := switched (M.map switch)
  refine (excess_congr measurable_fst ?_).trans_le he
  rw [Measure.map_map measurable_switch measurable_switch]
  exact (Measure.map_id (μ := M)).symm

end

variable {I : Type} [Fintype I] (μ : Grid.Law) (S U V : Finset Site)
    (g : I × Fin 2 → Observable)

local instance table_standard : StandardBorelSpace (I × Fin 2 → ℝ) := by
  have : Countable (I × Fin 2) := inferInstance
  exact StandardBorelSpace.pi_countable

def capture (p : Raw I) :=
  (((read S p.1, output g p),read V p.1),read U p.1)

def trueInfo : ℝ≥0∞ :=
  excess ((μ.toMeasure.prod (Grid.noise I)).map (capture S U V g)) measurable_fst

variable {g}

omit [Fintype I] in
theorem measurable_capture (hg : ∀ u, Measurable (g u)) :
    Measurable (capture S U V g) :=
  ((((continuous_read _).measurable.comp measurable_fst).prodMk
    (measurable_output hg)).prodMk ((continuous_read _).measurable.comp measurable_fst)).prodMk
      ((continuous_read _).measurable.comp measurable_fst)

theorem trueInfo_comm (hg : ∀ u, Measurable (g u)) :
    trueInfo μ S U V g = trueInfo μ S V U g := by
  have he := switch_excess ((μ.toMeasure.prod (Grid.noise I)).map (capture S V U g))
  refine (excess_congr measurable_fst ?_).trans he
  rw [Measure.map_map measurable_switch (measurable_capture _ _ _ hg)]
  rfl

def supplement (z : Pattern 2 S × (I × Fin 2 → ℝ)) (v : Pattern 2 (V \ S)) :
    Pattern 2 V :=
  read V (fillRegion (V \ S) (fillRegion S (exterior 0) z.1) v)

omit [Fintype I] in
theorem supplement_read (σ : SpinConfiguration 2) (y : I × Fin 2 → ℝ) :
    supplement S V (read S σ,y) (read (V \ S) σ) = read V σ := by
  funext i
  by_cases h : i.val ∈ S
  · have hn : i.val ∉ V \ S := fun hi => (Finset.mem_sdiff.mp hi).2 h
    simp only [supplement,LayerBridge.Exterior.read,fillRegion,dite_eq_right hn,dite_eq_left h]
  have hm := Finset.mem_sdiff.mpr ⟨i.property,h⟩
  simp only [supplement,LayerBridge.Exterior.read,fillRegion,dite_eq_left hm]

private theorem trim_right (hg : ∀ u, Measurable (g u)) :
    trueInfo μ S U V g ≤ trueInfo μ S U (V \ S) g := by
  have : StandardBorelSpace (Pattern 2 S × (I × Fin 2 → ℝ)) :=
    StandardBorelSpace.prod
  have : StandardBorelSpace ((Pattern 2 S × (I × Fin 2 → ℝ)) × Pattern 2 V) :=
    StandardBorelSpace.prod
  let f (p : (Pattern 2 S × (I × Fin 2 → ℝ)) × Pattern 2 (V \ S)) := (p.1,supplement S V p.1 p.2)
  have hf : Measurable f := measurable_fst.prodMk ((continuous_read V).measurable.comp
    ((continuous_fillRegion _).measurable.comp
      (((continuous_fill S (exterior 0)).measurable.comp measurable_fst.fst).prodMk measurable_snd)))
  have he := map_excess_le ((μ.toMeasure.prod (Grid.noise I)).map (capture S U (V \ S) g))
    hf measurable_fst
  have hr : Prod.map f id ∘ capture S U (V \ S) g = capture S U V g := by
    funext p
    simp only [Function.comp_apply,capture, Prod.map_apply,id_eq,f,supplement_read]
  refine (excess_congr measurable_fst ?_).trans_le he
  rw [Measure.map_map (hf.prodMap measurable_id) (measurable_capture _ _ _ hg),hr]

theorem trueInfo_trim (hg : ∀ u, Measurable (g u)) :
    trueInfo μ S U V g ≤ trueInfo μ S (U \ S) (V \ S) g := by
  refine (trim_right μ S U V hg).trans ?_
  rw [trueInfo_comm μ S U _ hg,trueInfo_comm μ S (U \ S) _ hg]
  exact trim_right μ S _ _ hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
