module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! Finitely many readings which are independent given the hidden state. The reading `i` has
the density `f i a ω` with respect to a common outcome law `ρ`. Fresh copies of the unread
outcomes show that a joint density with more readings has the correct marginals. See
research/critical-state/work/moderate.md, section 三, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge

variable {Ω A κ : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ]

/-- Positive continuous densities of total mass one. -/
structure Kernel (ρ : Measure A) (f : κ → A → Ω → ℝ) : Prop where
  continuous : ∀ i, Continuous (Function.uncurry (f i))
  pos : ∀ i a ω, 0 < f i a ω
  total : ∀ i ω, ∫ a, f i a ω ∂ρ = 1

/-- The outcomes at the readings of `J` are kept, the others are replaced. -/
def mix (J : Finset κ) (x y : κ → A) (i : κ) : A := if i ∈ J then x i else y i

/-- The likelihood of the readings in `J`. -/
def joint (f : κ → A → Ω → ℝ) (J : Finset κ) (x : κ → A) (ω : Ω) : ℝ := ∏ i ∈ J, f i (x i) ω

/-- A function of the outcomes at the readings of `J`. -/
def Local (J : Finset κ) (Φ : (κ → A) → ℝ) : Prop := ∀ x y, (∀ i ∈ J, x i = y i) → Φ x = Φ y

variable {ρ : Measure A} [IsProbabilityMeasure ρ] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : κ → A → Ω → ℝ} {J J' : Finset κ} {Φ Ψ : (κ → A) → ℝ} {G : Ω → ℝ}

omit [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] in
theorem Local.mono (h : Local J Φ) (hJ : J ⊆ J') : Local J' Φ :=
  fun x y he => h x y fun i hi => he i (hJ hi)

omit [TopologicalSpace A] [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
  [SecondCountableTopology A] [Fintype κ] in
theorem Local.mix (h : Local J Φ) (x y : κ → A) : Φ (mix J x y) = Φ x :=
  h _ _ fun i hi => by simp [Record.mix, hi]

omit [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω] [TopologicalSpace A] [CompactSpace A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ] [DecidableEq κ] in
theorem local_joint (ω : Ω) : Local J fun x => joint f J x ω := fun x y h =>
  Finset.prod_congr rfl fun i hi => by rw [h i hi]

omit [CompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [Fintype κ] in
theorem continuous_mix (J : Finset κ) :
    Continuous fun p : (κ → A) × (κ → A) => mix J p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ J
  · simp only [mix, hi, ite_true]
    fun_prop
  · simp only [mix, hi, ite_false]
    fun_prop

theorem mix_preserving (J : Finset κ) :
    MeasurePreserving (fun p : (κ → A) × (κ → A) => mix J p.1 p.2)
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ρ)) (Measure.pi fun _ => ρ) := by
  have h1 (i : κ) : MeasurePreserving (fun p : A × A => if i ∈ J then p.1 else p.2)
      (ρ.prod ρ) ρ := by
    by_cases hi : i ∈ J
    · simp only [hi, ite_true]
      exact measurePreserving_fst
    · simp only [hi, ite_false]
      exact measurePreserving_snd
  have h2 := measurePreserving_pi (fun _ : κ => ρ.prod ρ) (fun _ => ρ) h1
  exact h2.comp ((measurePreserving_arrowProdEquivProdArrow A A κ (fun _ => ρ)
    (fun _ => ρ)).symm _)

/-- Replace the outcomes outside `J` by fresh ones. -/
theorem integral_mix (J : Finset κ) (hΦ : Continuous Φ) :
    (∫ x, Φ x ∂Measure.pi fun _ => ρ) =
      ∫ x, ∫ y, Φ (mix J x y) ∂(Measure.pi fun _ => ρ) ∂(Measure.pi fun _ => ρ) := by
  have hg := mix_preserving (ρ := ρ) (κ := κ) J
  have h1 := integral_prod (fun p : (κ → A) × (κ → A) => Φ (mix J p.1 p.2))
    (integrable_continuous (μ := (Measure.pi fun _ => ρ).prod (Measure.pi fun _ => ρ))
      (hΦ.comp (continuous_mix J)))
  have h2 := integral_map (μ := (Measure.pi fun _ : κ => ρ).prod (Measure.pi fun _ => ρ))
    hg.measurable.aemeasurable (f := Φ) hΦ.aestronglyMeasurable
  rw [hg.map_eq] at h2
  exact h2.trans h1

/-- Independent outcomes at distinct readings. -/
theorem integral_table (J : Finset κ) (g : κ → A → ℝ) :
    ∫ x, ∏ i ∈ J, g i (x i) ∂(Measure.pi fun _ : κ => ρ) = ∏ i ∈ J, ∫ a, g i a ∂ρ := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : κ => ρ) (𝕜 := ℝ)
    fun i a => if i ∈ J then g i a else 1
  have h1 (x : κ → A) : (∏ i, if i ∈ J then g i (x i) else 1) = ∏ i ∈ J, g i (x i) := by simp
  have h2 (i : κ) : (∫ a, (if i ∈ J then g i a else 1) ∂ρ) = if i ∈ J then ∫ a, g i a ∂ρ else 1 := by
    split_ifs <;> simp
  simpa only [h1, h2, Finset.prod_ite_mem, Finset.univ_inter] using h

variable (hf : Kernel ρ f)
include hf

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ]
  [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.joint_continuous (J : Finset κ) :
    Continuous fun p : (κ → A) × Ω => joint f J p.1 p.2 :=
  continuous_finsetProd _ fun i _ => by
    have h : Continuous fun p : (κ → A) × Ω => (p.1 i, p.2) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact (hf.continuous i).comp h

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [CompactSpace A] [T2Space A] [BorelSpace A] [SecondCountableTopology A] [Fintype κ]
  [DecidableEq κ] [IsProbabilityMeasure ρ] in
theorem Kernel.joint_pos (J : Finset κ) (x : κ → A) (ω : Ω) : 0 < joint f J x ω :=
  Finset.prod_pos fun i _ => hf.pos i (x i) ω

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω] in
/-- A reading outside the support of `Φ` has total mass one. -/
theorem Kernel.integral_joint (hJ : J ⊆ J') (hΦ : Continuous Φ) (hl : Local J Φ) (ω : Ω) :
    ∫ x, Φ x * joint f J' x ω ∂(Measure.pi fun _ => ρ) =
      ∫ x, Φ x * joint f J x ω ∂(Measure.pi fun _ => ρ) := by
  have hc : Continuous fun x : κ → A => joint f J' x ω :=
    (hf.joint_continuous J').comp (continuous_id.prodMk continuous_const)
  refine (integral_mix J (Φ := fun x => Φ x * joint f J' x ω) (hΦ.mul hc)).trans ?_
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 (y : κ → A) : joint f J' (mix J x y) ω =
      joint f J x ω * ∏ i ∈ J' \ J, f i (y i) ω := by
    rw [joint, ← Finset.prod_sdiff hJ, mul_comm]
    refine congrArg₂ (· * ·) ((local_joint ω).mix x y)
      (Finset.prod_congr rfl fun i hi => ?_)
    rw [mix, ite_eq_right (Finset.mem_sdiff.mp hi).2]
  have h2 := integral_table (ρ := ρ) (J' \ J) fun i a => f i a ω
  simp only [hf.total, Finset.prod_const_one] at h2
  simp only [hl.mix, h1, integral_const_mul, h2, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record
end
