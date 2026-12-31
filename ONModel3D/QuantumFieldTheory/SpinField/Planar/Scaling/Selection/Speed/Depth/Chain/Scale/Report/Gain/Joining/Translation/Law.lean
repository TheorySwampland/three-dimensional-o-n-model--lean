module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Channel

/-! Translation invariance for the whole lattice law and all its corrected channel iterates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open UniqueCFT.Observation

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {b : ℕ}
    {W : Series A} {μ : Letters A} {t : ℝ}

def Represents (W : Series A) (μ : Letters A) (t : ℝ) : Prop :=
  ∀ {V : Finset Site} {f : Test A}, Reads V f →
    HasSum (fun k => W k f * t^k) (expect μ f)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem test (S : Finset Site) (x : ↥S → A) :
    Reads S ((cylinder (α := fun _ : Site => A) S {x}).indicator (fun _ => (1:ℝ))) := by
  refine ⟨fun w v e => ?_,fun w => by unfold Set.indicator; split <;> norm_num,
    fun w => by unfold Set.indicator; split <;> norm_num⟩
  have he : S.restrict w = S.restrict v := funext fun i => e i i.property
  simp only [Set.indicator,mem_cylinder,he]

variable [Nonempty A]

theorem Represents.homogeneous (h : Represents W μ t) (hi : ∀ k, Invariant W k) :
    Homogeneous μ := by
  intro a
  apply entries_injective
  funext S x
  let f := (cylinder (α := fun _ : Site => A) S {x}).indicator (fun _ => (1:ℝ))
  have hf : Reads S f := test S x
  have hs : expect μ (f ∘ Reference.shift a) = expect μ f := by
    apply (h (hf.shift a)).unique
    simpa only [fun k => hi k hf a] using h hf
  have he (p : Letters A) : expect p f = entries p S x := by
    have hm : MeasurableSet (cylinder (α := fun _ : Site => A) S {x}) :=
      (Finset.measurable_restrict S) (measurableSet_singleton _)
    unfold expect f
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  rw [← he,← he,expect,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable_shift a).aemeasurable
      (Carrier.Spin.word_measurable hf.support).aestronglyMeasurable]
  exact hs

theorem Represents.layers (h : Represents W μ t) (hi : ∀ k, Invariant W k)
    {p : ℕ → Letters A} {K : ℕ → Channel b A}
    (h₀ : p 0 = μ) (hp : ∀ i, (K i).push (p i) = p (i+1)) (i : ℕ) :
    Homogeneous (p i) := by
  induction i with
  | zero => rw [h₀]; exact h.homogeneous hi
  | succ i ih => rw [← hp]; exact (K i).homogeneous ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
