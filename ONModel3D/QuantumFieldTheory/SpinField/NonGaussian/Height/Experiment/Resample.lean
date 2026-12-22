module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Result
public import Mathlib.Probability.ProductMeasure

/-! Independent coefficient tables. Resampling a single wave leaves
the whole law unchanged, even for a test depending on other waves
at both coarser and finer levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open MeasureTheory Set
open Wave (Coeff)
open scoped ENNReal

def law : Measure Table := Measure.infinitePi fun _ : ℕ => Normal.law

instance lawProbability : IsProbabilityMeasure law := by unfold law; infer_instance

def replaceAt (n : ℕ) (p : Table × Coeff) : Table := Function.update p.1 n p.2

theorem measurable_replaceAt (n : ℕ) : Measurable (replaceAt n) := by
  apply Measurable.of_eval
  intro i
  by_cases hi : i = n
  · subst i
    simp only [replaceAt,Function.update_self]
    exact measurable_snd
  · simp only [replaceAt,Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

theorem preimage_pi (n : ℕ) (s : Finset ℕ) (t : ℕ → Set Coeff) :
    replaceAt n ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (↑(s.erase n) : Set ℕ) t ×ˢ (if n ∈ s then t n else univ) := by
  ext p
  rw [mem_preimage,Set.mem_prod,Set.mem_pi,Set.mem_pi]
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨hne,his⟩ := Finset.mem_erase.mp hi
      simpa only [replaceAt,Function.update_of_ne hne] using h i his
    · split
      · simpa only [replaceAt,Function.update_self] using h n ‹n ∈ s›
      · exact mem_univ _
  · rintro ⟨h,h'⟩ i hi
    by_cases he : i = n
    · subst i
      simpa only [replaceAt,Function.update_self,ite_eq_left (show n ∈ s from hi)] using h'
    · rw [replaceAt,Function.update_of_ne he]
      exact h i (Finset.mem_erase.mpr ⟨he,hi⟩)

theorem resample (n : ℕ) : MeasurePreserving (replaceAt n) (law.prod Normal.law) law := by
  refine ⟨measurable_replaceAt n,?_⟩
  unfold law
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_replaceAt n)
    (.pi s.countable_toSet (fun i _ => ht i)),preimage_pi,Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases hn : n ∈ s
  · rw [ite_eq_left hn]
    exact Finset.prod_erase_mul _ _ hn
  · rw [ite_eq_right hn,measure_univ,mul_one,Finset.erase_eq_of_notMem hn]

theorem refresh (n : ℕ) {f : Table → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂law) = ∫⁻ ω, ∫⁻ c, f (Function.update ω n c) ∂Normal.law ∂law := by
  have h := resample n
  have he : (∫⁻ p, f (replaceAt n p) ∂law.prod Normal.law) = ∫⁻ ω, f ω ∂law := by
    rw [← lintegral_map hf h.measurable,h.map_eq]
  exact he.symm.trans (lintegral_prod _ (hf.comp h.measurable).aemeasurable)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
