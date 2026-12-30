module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor

/-! Conditional values of a local letter test, with an arbitrary underlying
probability. Disjoint readings multiply before taking the outer integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory ProbabilityTheory Reference Carrier Reflect.Readout
open Finset UniqueCFT.Observation
open scoped Classical

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    {V W : Finset Site} {f g : (Site → A) → ℝ}

def sample (U : Sensor Ω A) (ω : Ω) : Letters A := ⟨U.given ω,inferInstance⟩

def value (U : Sensor Ω A) (f : (Site → A) → ℝ) (ω : Ω) := expect (sample U ω) f

omit [Nonempty A] in
theorem sample_entries (U : Sensor Ω A) (ω : Ω) (V : Finset Site) (x : ↥V → A) :
    entries (sample U ω) V x = ∏ i : ↥V, (U.read ω i.val).mass (x i) := by
  rw [entries,Measure.real_def]
  change (U.given ω _).toReal = _
  rw [U.given_cylinder,ENNReal.toReal_ofReal]
  exact prod_nonneg fun _ _ => (UniqueCFT.Report.Law.positive _ _).le

omit [Nonempty A] in
theorem expect_word {F : (↥V → A) → ℝ} (h : ∀ w, f w = F (V.restrict w)) (p : Letters A) :
    expect p f = Meet.Mixing.mean p V F := by
  have hi := integral_map (μ := p.toMeasure) (measurable_restrict V).aemeasurable
    (measurable_of_countable F).aestronglyMeasurable
  rw [integral_fintype (Integrable.of_finite)] at hi
  refine (integral_congr_ae (.of_forall h)).trans (hi.symm.trans ?_)
  refine sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul,Measure.real_def,Measure.map_apply (measurable_restrict V)
    (measurableSet_singleton x)]
  rfl

omit [Nonempty A] in
theorem value_word (U : Sensor Ω A) {F : (↥V → A) → ℝ}
    (h : ∀ w, f w = F (V.restrict w)) :
    value U f = Meet.Mixing.Private.observe U V F := by
  funext ω
  rw [value,expect_word h]
  simp only [Meet.Mixing.mean,sample_entries]
  rfl

theorem value_mean (U : Sensor Ω A) (hf : Reads V f) (p : ProbabilityMeasure Ω) :
    ∫ ω, value U f ω ∂p.toMeasure = expect (U.draw p) f := by
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  rw [value_word U hF,Meet.Mixing.Private.integral,expect_word hF]

theorem value_unit (U : Sensor Ω A) (hf : Reads V f) (ω : Ω) :
    value U f ω ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨hf.expect_nonneg _,?_⟩
  exact (integral_mono (Spin.word_integrable hf.support (U.given ω)) (integrable_const 1)
    hf.unit).trans_eq (by simp)

theorem value_mul (U : Sensor Ω A) (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W) :
    value U (f*g) = value U f * value U g := by
  funext ω
  have hi : iIndepFun (fun i (w : Site → A) => w i) (U.given ω) := by
    have h (i : Site) : IsProbabilityMeasure (finiteLaw (U.read ω i).mass) :=
      finiteLaw_probability (fun a => ((U.read ω i).positive a).le) (U.read ω i).total
    exact iIndepFun_infinitePi (P := fun i => finiteLaw (U.read ω i).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  obtain ⟨G,hG⟩ := Spin.read_word hg.support
  have hh : IndepFun f g (U.given ω) := by
    rw [show f = F ∘ (fun (w : Site → A) (i : ↥V) => w i) from funext hF,
      show g = G ∘ (fun (w : Site → A) (i : ↥W) => w i) from funext hG]
    exact (hi.indepFun_finset V W hd fun i => measurable_pi_apply i).comp
      (measurable_of_countable F) (measurable_of_countable G)
  exact hh.integral_mul_eq_mul_integral (Spin.word_measurable hf.support).aestronglyMeasurable
    (Spin.word_measurable hg.support).aestronglyMeasurable

theorem pair (U : Sensor Ω A) (p : ProbabilityMeasure Ω)
    (hf : Reads V f) (hg : Reads W g) (hd : Disjoint V W) :
    expect (U.draw p) (f*g) = ∫ ω, value U f ω * value U g ω ∂p.toMeasure := by
  rw [← value_mean U (hf.mul hg),value_mul U hf hg hd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
