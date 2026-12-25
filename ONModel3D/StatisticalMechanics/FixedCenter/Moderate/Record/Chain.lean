module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Posterior
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The chain rule for conditionally independent readings. The relative entropy of the outcomes
with respect to the product of the single marginals is at most a sum of mean square
distances between posterior and prior densities. See
research/critical-state/work/moderate.md, section 三, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J J₀ S : Finset κ} {i : κ} {c : ℝ}

/-- The prior density of one reading. -/
def single (μ : Measure Ω) (f : κ → A → Ω → ℝ) (i : κ) (a : A) : ℝ := ∫ ω, f i a ω ∂μ

/-- The readings in `J₀` with their joint density and those in `S` as if independent. -/
def split (μ : Measure Ω) (f : κ → A → Ω → ℝ) (J₀ S : Finset κ) (x : κ → A) : ℝ :=
  evidence μ f J₀ x * ∏ i ∈ S, single μ f i (x i)

/-- The entropy of the readings in `J₀ ∪ S` relative to `split`. -/
def excessEntropy (μ : Measure Ω) (ρ : Measure A) (f : κ → A → Ω → ℝ) (J₀ S : Finset κ) : ℝ :=
  ∫ x, evidence μ f (J₀ ∪ S) x * Real.log (evidence μ f (J₀ ∪ S) x / split μ f J₀ S x)
    ∂Measure.pi fun _ => ρ

variable (hf : Kernel ρ f)
include hf

omit [SecondCountableTopology Ω] [BorelSpace A] [Fintype κ] [DecidableEq κ]
  [IsProbabilityMeasure ρ] in
theorem Kernel.single_continuous (i : κ) : Continuous (single μ f i) := by
  change Continuous fun a => ∫ ω, f i a ω ∂μ
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ) (hf.continuous i) isCompact_univ

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ]
  [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.section_continuous (i : κ) (a : A) : Continuous (f i a) :=
  (hf.continuous i).comp (continuous_const.prodMk continuous_id)

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.le_single (hc : ∀ i a ω, c ≤ f i a ω) (i : κ) (a : A) : c ≤ single μ f i a := by
  have h := integral_mono (μ := μ) (integrable_const c)
    (integrable_continuous (hf.section_continuous i a)) (hc i a)
  simpa [single] using h

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.single_pos (i : κ) (a : A) : 0 < single μ f i a := by
  refine (integral_pos_iff_support_of_nonneg (fun ω => (hf.pos i a ω).le)
    (integrable_continuous (hf.section_continuous i a))).mpr ?_
  rw [show Function.support (f i a) = Set.univ from
    Set.eq_univ_of_forall fun ω => (hf.pos i a ω).ne', measure_univ]
  exact one_pos

omit [T2Space A] [Fintype κ] [DecidableEq κ] in
theorem Kernel.integral_single (i : κ) : ∫ a, single μ f i a ∂ρ = 1 := by
  have h := integral_integral_swap (μ := ρ) (ν := μ) (f := f i)
    (integrable_continuous (hf.continuous i))
  simp only [hf.total, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact h

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.split_continuous : Continuous (split μ f J₀ S) :=
  hf.evidence_continuous.mul (continuous_finsetProd _ fun i _ =>
    (hf.single_continuous i).comp (continuous_apply i))

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.split_pos (x : κ → A) : 0 < split μ f J₀ S x :=
  mul_pos (hf.evidence_pos x) (Finset.prod_pos fun i _ => hf.single_pos i (x i))

omit [SecondCountableTopology Ω] [BorelSpace A] [DecidableEq κ] [IsProbabilityMeasure ρ] in
/-- The posterior mean depends continuously on the outcomes and on a parameter. -/
theorem Kernel.predict_continuous (J : Finset κ) (i : κ) :
    Continuous fun p : (κ → A) × A => post μ f J (f i p.2) p.1 := by
  have h1 : Continuous fun q : ((κ → A) × A) × Ω => f i q.1.2 q.2 * joint f J q.1.1 q.2 := by
    have h2 : Continuous fun q : ((κ → A) × A) × Ω => (q.1.2, q.2) := by fun_prop
    have h3 : Continuous fun q : ((κ → A) × A) × Ω => (q.1.1, q.2) := by fun_prop
    exact ((hf.continuous i).comp h2).mul ((hf.joint_continuous J).comp h3)
  have h4 : Continuous fun p : (κ → A) × A => moment μ f J (f i p.2) p.1 := by
    change Continuous fun p : (κ → A) × A => ∫ ω, f i p.2 ω * joint f J p.1 ω ∂μ
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun (p : (κ → A) × A) ω => f i p.2 ω * joint f J p.1 ω) h1 isCompact_univ
  exact h4.div (hf.evidence_continuous.comp continuous_fst) fun p => (hf.evidence_pos p.1).ne'

omit [T2Space A] [Fintype κ] [DecidableEq κ] in
theorem Kernel.integral_predict (x : κ → A) : ∫ a, post μ f J (f i a) x ∂ρ = 1 := by
  have hc : Continuous fun q : A × Ω => f i q.1 q.2 * joint f J x q.2 :=
    (hf.continuous i).mul ((hf.joint_continuous J).comp (continuous_const.prodMk continuous_snd))
  have h := integral_integral_swap (μ := ρ) (ν := μ)
    (f := fun a ω => f i a ω * joint f J x ω) (integrable_continuous hc)
  simp only [integral_mul_const, hf.total] at h
  simp only [post, integral_div]
  rw [div_eq_one_iff_eq (hf.evidence_pos x).ne']
  exact h

omit hf in
/-- A reading outside `J` has an independent outcome. -/
theorem integral_fresh (hi : i ∉ J) {Θ : (κ → A) → A → ℝ} (hc : Continuous (Function.uncurry Θ))
    (hl : ∀ a, Local J fun x => Θ x a) :
    ∫ x, Θ x (x i) ∂(Measure.pi fun _ => ρ) = ∫ x, ∫ a, Θ x a ∂ρ ∂(Measure.pi fun _ => ρ) := by
  have h1 : Continuous fun x : κ → A => Θ x (x i) :=
    hc.comp (continuous_id.prodMk (continuous_apply i))
  refine (integral_mix J h1).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  have h2 (y : κ → A) : Θ (mix J x y) (mix J x y i) = Θ x (y i) := by
    rw [show mix J x y i = y i from ite_eq_right hi]
    exact (hl (y i)).mix x y
  simp only [h2]
  have hp := measurePreserving_eval (fun _ : κ => ρ) i
  have h3 : Continuous (Θ x) := hc.comp (continuous_const.prodMk continuous_id)
  have h4 := integral_map (μ := Measure.pi fun _ : κ => ρ) hp.measurable.aemeasurable
    (f := Θ x) h3.aestronglyMeasurable
  rw [hp.map_eq] at h4
  exact h4.symm

omit [SecondCountableTopology Ω] [CompactSpace A] [T2Space A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [IsProbabilityMeasure ρ] in
theorem Kernel.evidence_insert (hi : i ∉ J) (x : κ → A) :
    evidence μ f (insert i J) x = evidence μ f J x * post μ f J (f i (x i)) x := by
  rw [hf.evidence_mul_post]
  simp only [evidence, moment, joint, Finset.prod_insert hi, one_mul]

omit [SecondCountableTopology Ω] [DecidableEq κ] in
theorem Kernel.gap_continuous (J : Finset κ) (i : κ) :
    Continuous fun a => gap μ ρ f J (f i a) (single μ f i a) := by
  have h : Continuous fun p : A × (κ → A) =>
      evidence μ f J p.2 * (post μ f J (f i p.1) p.2 - single μ f i p.1) ^ 2 :=
    (hf.evidence_continuous.comp continuous_snd).mul
      ((((hf.predict_continuous J i).comp (continuous_snd.prodMk continuous_fst)).sub
        ((hf.single_continuous i).comp continuous_fst)).pow 2)
  change Continuous fun a => ∫ x, evidence μ f J x *
    (post μ f J (f i a) x - single μ f i a) ^ 2 ∂Measure.pi fun _ => ρ
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : κ => ρ) h isCompact_univ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
