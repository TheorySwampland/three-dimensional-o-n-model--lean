module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Restore

/-! Read signed Taylor densities through private letter kernels with disjoint support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset hiding expect
open ProbabilityTheory Carrier UniqueCFT.Observation Recovery.Smooth.Exterior

variable {A Ω : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [MeasurableSpace Ω] {V W : Finset Site} {f g : Test A}

theorem signed_pair (U : Sensor Ω A) (μ : ProbabilityMeasure Ω)
    (hf : DependsOn f (V : Set Site)) (hg : DependsOn g (W : Set Site)) (hd : Disjoint V W) :
    expect (U.draw μ) (f*g) = ∫ ω, value U f ω * value U g ω ∂μ.toMeasure := by
  have hm : DependsOn (f*g) (↑(V ∪ W) : Set Site) := by
    intro w w' h
    exact congrArg₂ (· * ·) (hf (fun i hi => h i (mem_union_left _ hi)))
      (hg (fun i hi => h i (mem_union_right _ hi)))
  obtain ⟨H,hH⟩ := Spin.read_word hm
  rw [expect_word hH,← Meet.Mixing.Private.integral,← value_word U hH]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hi : iIndepFun (fun i (w : Site → A) => w i) (U.given ω) := by
    have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read ω i).mass) :=
      finiteLaw_probability (fun a => ((U.read ω i).positive a).le) (U.read ω i).total
    exact iIndepFun_infinitePi (P := fun i => finiteLaw (U.read ω i).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  obtain ⟨F,hF⟩ := Spin.read_word hf
  obtain ⟨G,hG⟩ := Spin.read_word hg
  have hh : IndepFun f g (U.given ω) := by
    rw [show f = F ∘ (fun (w : Site → A) (i : ↥V) => w i) from funext hF,
      show g = G ∘ (fun (w : Site → A) (i : ↥W) => w i) from funext hG]
    exact (hi.indepFun_finset V W hd fun i => measurable_pi_apply i).comp
      (measurable_of_countable F) (measurable_of_countable G)
  exact hh.integral_mul_eq_mul_integral (Spin.word_measurable hf).aestronglyMeasurable
    (Spin.word_measurable hg).aestronglyMeasurable

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem signed_bound (U : Sensor Ω A) {M : ℝ} (hg : ∀ w, |g w| ≤ M) (ω : Ω) :
    |value U g ω| ≤ M := by
  rw [value,expect,← Real.norm_eq_abs]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (sample U ω).toMeasure) (f := g) (C := M) (.of_forall fun w => hg w)

theorem signed_local (U : Sensor (Field 2) A) (hg : DependsOn g (W : Set Site))
    {D : Set (QFTInfra.Foundation.Point 2)}
    (hm : ∀ i ∈ W, ∀ x, Measurable[information D] (fun ω => (U.read ω i).mass x)) :
    Measurable[information D] (value U g) := by
  obtain ⟨F,hF⟩ := Spin.read_word hg
  rw [value_word U hF]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ measurable_const
  change Measurable[information D] (fun ω => ∏ i : ↥W, (U.read ω i.val).mass (y i))
  exact Finset.measurable_prod _ fun i _ => hm _ i.property _

theorem agree (U V' : Sensor Ω A) (hf : DependsOn f (V : Set Site))
    (he : ∀ i ∈ V, ∀ ω, U.read ω i = V'.read ω i) :
    value U f = value V' f := by
  obtain ⟨F,hF⟩ := Spin.read_word hf
  funext ω
  rw [value,value,expect_word hF,expect_word hF]
  refine sum_congr rfl fun x _ => congrArg (· * F x) ?_
  rw [sample_entries,sample_entries]
  exact prod_congr rfl fun i _ => by rw [he _ i.property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
