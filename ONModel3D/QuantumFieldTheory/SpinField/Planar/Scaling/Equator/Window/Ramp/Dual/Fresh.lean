module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Posterior.Noise
public import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The reference coordinates are independent Haar spins and
independent two-dimensional unit Gaussians. The index set of available
precisions need not be countable. Every test uses only finitely many. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

section

variable {I X : Type} [DecidableEq I] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]

/-- Overwriting one entry by a fresh sample leaves a product law unchanged. -/
theorem refresh (i : I) :
    MeasurePreserving (fun p : (I → X) × X => Function.update p.1 i p.2)
      ((Measure.infinitePi fun _ : I => μ).prod μ) (Measure.infinitePi fun _ => μ) := by
  let update := fun p : (I → X) × X => Function.update p.1 i p.2
  have hm : Measurable update := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j = i
    · subst j
      simpa only [update, Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : (I → X) × X → _))
    · simp only [update, Function.update_of_ne hj]
      exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hm, ?_⟩
  apply Measure.eq_infinitePi
  intro s t ht
  have he : update ⁻¹' Set.pi (s : Set I) t =
      Set.pi (↑(s.erase i) : Set I) t ×ˢ (if i ∈ s then t i else Set.univ) := by
    ext p
    rw [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_pi]
    constructor
    · intro h
      constructor
      · intro j hj
        obtain ⟨hj, hs⟩ := mem_erase.mp hj
        simpa only [update, Function.update_of_ne hj] using h j hs
      · split
        · simpa only [update, Function.update_self] using h i ‹i ∈ s›
        · exact Set.mem_univ _
    · rintro ⟨h, h'⟩ j hj
      by_cases he : j = i
      · subst j
        simpa only [update, Function.update_self, ite_eq_left (show i ∈ s from hj)] using h'
      · simp only [update, Function.update_of_ne he]
        exact h j (mem_erase.mpr ⟨he, hj⟩)
  rw [Measure.map_apply hm (.pi s.countable_toSet fun j _ => ht j),
    he, Measure.prod_prod, Measure.infinitePi_pi _ (fun j _ => ht j)]
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi]
    exact prod_erase_mul _ _ hi
  · rw [ite_eq_right hi, measure_univ, mul_one, erase_eq_of_notMem hi]

end

abbrev Tag := Site × ℝ
abbrev Sample := Channel.Field × (Tag → Channel.Vector)

abbrev spins : Measure Channel.Field := Measure.infinitePi fun _ : Site => sphereLaw 2
abbrev noise : Measure (Tag → Channel.Vector) := Measure.infinitePi fun _ : Tag => Heat.noise (Fin 2)
abbrev base := spins.prod noise

def same : Agreement Label Sample
  | .inl i, x, y => x.1 i = y.1 i
  | .inr j, x, y => x.2 j = y.2 j

def spinReset (i : Site) : Reset same base (.inl i) (Spin 2) where
  ρ := ⟨sphereLaw 2, inferInstance⟩
  put p := (Function.update p.1.1 i p.2, p.1.2)
  fresh := ((refresh (sphereLaw 2) i).prod (MeasurePreserving.id noise)).comp
    (((measurePreserving_prodAssoc spins (sphereLaw 2) noise).symm _).comp
      (((MeasurePreserving.id spins).prod Measure.measurePreserving_swap).comp
        (measurePreserving_prodAssoc spins noise (sphereLaw 2))))
  fixed := by
    rintro x z (j|j) hj
    · exact Function.update_of_ne (fun e => hj (congrArg Sum.inl e)) _ _
    · rfl
  matchAt := by
    rintro x y z (j|j) h
    · by_cases he : j = i
      · subst j
        simp [same]
      · simp only [same, Function.update_of_ne he]
        exact h.resolve_left (fun e => he (Sum.inl.inj e))
    · exact h.resolve_left (by simp)

def replace (j : Tag) (p : Sample × Channel.Vector) : Sample :=
  (p.1.1, Function.update p.1.2 j p.2)

theorem noise_fresh (μ : Measure Channel.Field) [IsProbabilityMeasure μ] (j : Tag) :
    MeasurePreserving (replace j) ((μ.prod noise).prod (Heat.noise (Fin 2))) (μ.prod noise) :=
  ((MeasurePreserving.id μ).prod (refresh (Heat.noise (Fin 2)) j)).comp
    (measurePreserving_prodAssoc μ noise (Heat.noise (Fin 2)))

def noiseReset (j : Tag) : Reset same base (.inr j) Channel.Vector where
  ρ := ⟨Heat.noise (Fin 2), inferInstance⟩
  put := replace j
  fresh := noise_fresh spins j
  fixed := by
    rintro x z (k|k) hk
    · rfl
    · exact Function.update_of_ne (fun e => hk (congrArg Sum.inr e)) _ _
  matchAt := by
    rintro x y z (k|k) h
    · exact h.resolve_left (by simp)
    · by_cases he : k = j
      · subst k
        simp [replace, same]
      · simp only [replace, same, Function.update_of_ne he]
        exact h.resolve_left (fun e => he (Sum.inr.inj e))

theorem independent : Dual.Independent same base := by
  rintro (i|j)
  · exact ⟨_, _, ⟨spinReset i⟩⟩
  · exact ⟨_, _, ⟨noiseReset j⟩⟩


/-- The signal and the observation are expressed in unit-noise
coordinates. X is the normalization for precision. -/
def signal (X : ℝ) (j : Tag) (σ : Channel.Field) : Channel.Vector :=
  Real.sqrt (j.2 / X) • Channel.signal j.1 σ

def record (X : ℝ) (p : Sample) : Sample :=
  (p.1, fun j => signal X j p.1 + p.2 j)

variable (ν : Channel.State) (X : ℝ)

theorem continuous_signal (j : Tag) : Continuous (signal X j) :=
  (continuous_const (y := Real.sqrt (j.2 / X))).smul (Channel.continuous_signal j.1)

theorem measurable_record : Measurable (record X) :=
  measurable_fst.prodMk (Measurable.of_eval fun j =>
    (((continuous_signal X j).measurable.comp measurable_fst).add
      ((measurable_pi_apply j).comp measurable_snd)))

def law := (ν.toMeasure.prod noise).map (record X)

instance law_probability : IsProbabilityMeasure (law ν X) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_record X).aemeasurable).mpr inferInstance

theorem preserving : MeasurePreserving (record X) (ν.toMeasure.prod noise) (law ν X) :=
  ⟨measurable_record X, rfl⟩

def score (a z : Channel.Vector) := ∑ k, (a k * z k - a k ^ 2 / 2)

def entry (j : Tag) (p : Sample) := score (signal X j p.1) (p.2 j)

theorem measurable_entry (j : Tag) : Measurable (entry X j) := by
  have hs := (continuous_signal X j).measurable
  unfold entry score
  fun_prop

theorem tilted (a z : Channel.Vector) :
    Heat.pdf 1 0 z * Real.exp (score a z) = Heat.pdf 1 a z := by
  unfold score Heat.pdf
  rw [Real.exp_sum, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  simp only [ProbabilityTheory.gaussianPDFReal, one_pow, Real.toNNReal_one, NNReal.coe_one,
    Pi.zero_apply, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem tilt (a : Channel.Vector) (f : Channel.Vector → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (a + z) ∂Heat.noise (Fin 2)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (score a z)) * f z ∂Heat.noise (Fin 2) := by
  have hm (b : Channel.Vector) : Measurable fun z => ENNReal.ofReal (Heat.pdf 1 b z) :=
    ((Heat.continuous_pdf (ι := Fin 2) 1).comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hn (b : Channel.Vector) : (Heat.noise (Fin 2)).map (fun z => b + z) =
      volume.withDensity (fun z => ENNReal.ofReal (Heat.pdf 1 b z)) := by
    simpa only [one_smul] using Heat.noise_density one_pos b
  have h₀ : Heat.noise (Fin 2) =
      volume.withDensity (fun z => ENNReal.ofReal (Heat.pdf 1 (0 : Channel.Vector) z)) := by
    simpa using hn 0
  have hs : Measurable (score a) := by unfold score; fun_prop
  have hg : Measurable fun z => ENNReal.ofReal (Real.exp (score a z)) * f z :=
    hs.exp.ennreal_ofReal.mul hf
  have ha : Measurable (fun z : Channel.Vector => a + z) := measurable_const.add measurable_id
  rw [← lintegral_map hf ha, hn, h₀,
    lintegral_withDensity_eq_lintegral_mul _ (hm a) hf,
    lintegral_withDensity_eq_lintegral_mul _ (hm 0) hg]
  refine lintegral_congr fun z => ?_
  simp only [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Heat.pdf_nonneg _ _ _), tilted]

theorem score_integrable (j : Tag) : Integrable (entry X j) (law ν X) := by
  apply ((preserving ν X).integrable_comp (measurable_entry X j).aestronglyMeasurable).mp
  have hp := measurePreserving_eval_infinitePi (fun _ : Tag => Heat.noise (Fin 2)) j
  have ht (k : Fin 2) : Integrable (fun z : Tag → Channel.Vector => z j k) noise :=
    hp.integrable_comp_of_integrable ((Heat.integrable_noise (Fin 2)).eval k)
  have hs (k : Fin 2) : Continuous fun σ => signal X j σ k :=
    (continuous_apply k).comp (continuous_signal X j)
  have hv (k : Fin 2) := (hs k).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  have hw (k : Fin 2) := ((hs k).pow 2).integrable_of_hasCompactSupport (μ := ν.toMeasure)
    (.of_compactSpace _)
  change Integrable (fun p : Sample => ∑ k, (signal X j p.1 k *
    (signal X j p.1 k + p.2 j k) - signal X j p.1 k ^ 2 / 2)) _
  simp only [mul_add, ← sq]
  exact integrable_finsetSum _ fun k _ =>
    (((hw k).comp_fst noise).add ((hv k).mul_prod (ht k))).sub
      (((hw k).comp_fst noise).div_const 2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.White
end
