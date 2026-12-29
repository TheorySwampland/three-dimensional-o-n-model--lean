module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A single binary record retains the whole L² subspace of a sub-sigma-algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record

open MeasureTheory TopologicalSpace MeasurableSpace
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}

def Generates (μ : @Measure Ω mΩ) (m : MeasurableSpace Ω) (c : Ω → Product.Code) : Prop :=
  @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ ≤
    @lpMeas Ω ℝ ℝ _ _ _ (MeasurableSpace.comap c inferInstance) mΩ 2 μ

omit mΩ in
private theorem code_countablyGenerated (n : MeasurableSpace Ω) [@CountablyGenerated Ω n] :
    ∃ c : Ω → Product.Code, Measurable[n] c ∧ MeasurableSpace.comap c inferInstance = n := by
  classical
  let s := @natGeneratingSequence Ω n _
  let c (ω : Ω) (i : ℕ) : Bool := (s i).piecewise (fun _ => true) (fun _ => false) ω
  have hc : Measurable[n] c := Measurable.of_eval fun i =>
    measurable_const.piecewise (@measurableSet_natGeneratingSequence Ω n _ i) measurable_const
  refine ⟨c,hc,le_antisymm hc.comap_le ?_⟩
  rw [← @generateFrom_natGeneratingSequence Ω n _]
  apply generateFrom_le
  rintro _ ⟨i,rfl⟩
  refine ⟨(fun w : Product.Code => w i) ⁻¹' {true},
    (measurable_pi_apply i) (measurableSet_singleton true),?_⟩
  ext ω
  change c ω i = true ↔ ω ∈ s i
  by_cases h : ω ∈ s i <;> simp [c,h]

theorem exists_generator (μ : @Measure Ω mΩ) [IsFiniteMeasure μ] [@MeasurableSpace.CountablyGenerated Ω mΩ]
    (hm : m ≤ mΩ) : ∃ c : Ω → Product.Code, Measurable[m] c ∧ @Generates Ω mΩ μ m c := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  let V := @lpMeas Ω ℝ ℝ _ _ _ m mΩ 2 μ
  let : SeparableSpace V := inferInstance
  obtain ⟨x,hx⟩ := exists_dense_seq V
  have hxmeas (i : ℕ) : AEStronglyMeasurable[m] (fun ω => (x i).val ω) μ :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (x i).property
  choose f hf hef using hxmeas
  let read (ω : Ω) (i : ℕ) := f i ω
  let n := MeasurableSpace.comap read inferInstance
  have hm' : Measurable[m] read := @Measurable.of_eval Ω ℕ (fun _ => ℝ) m _ read fun i =>
    (hf i).measurable
  have hn : n ≤ m := hm'.comap_le
  let : @CountablyGenerated Ω n := CountablyGenerated.comap read
  obtain ⟨c,hc,he⟩ := code_countablyGenerated n
  refine ⟨c,hc.mono hn le_rfl,?_⟩
  unfold Generates
  rw [he]
  let W := @lpMeas Ω ℝ ℝ _ _ _ n mΩ 2 μ
  have hclosed : IsClosed {y : V | y.val ∈ W} :=
    (isClosed_aestronglyMeasurable (μ := μ) (hn.trans hm)).preimage continuous_subtypeVal
  have hsub : Set.range x ⊆ {y : V | y.val ∈ W} := by
    rintro _ ⟨i,rfl⟩
    have hi : Measurable[n] (f i) := (measurable_pi_apply i).comp (comap_measurable read)
    exact (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) (m := n) (μ := μ)).mpr
      (hi.stronglyMeasurable.aestronglyMeasurable.congr (hef i).symm)
  intro y hy
  exact closure_minimal hsub hclosed (hx ⟨y,hy⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record
end
