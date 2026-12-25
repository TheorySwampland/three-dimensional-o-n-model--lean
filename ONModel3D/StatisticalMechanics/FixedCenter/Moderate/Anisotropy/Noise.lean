module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Linearize
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Readings of a finite spin system together with independent standard
Gaussian variables, critical-state/work/moderate.md, section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory ProbabilityTheory LeeYang

variable {N : ℕ+} {I K : Type} [Fintype K]


/-- Stated separately, since the search tries countable index types first. -/
theorem sfinite_spins (I : Type) [Fintype I] (N : ℕ+) : SFinite (prior I N) :=
  instSFiniteOfSigmaFinite

/-- Independent standard Gaussian variables. -/
abbrev noise (K : Type) [Fintype K] : Measure (K → ℝ) := Measure.pi fun _ => gaussianReal 0 1

theorem sfinite_noise (K : Type) [Fintype K] : SFinite (noise K) := instSFiniteOfSigmaFinite

/-- The product of the Gaussian variables and the free spins. -/
abbrev base (K I : Type) [Fintype K] [Fintype I] (N : ℕ+) : Measure ((K → ℝ) × (I → Spin N)) :=
  (noise K).prod (prior I N)

/-- Continuous readings with exponential growth in the Gaussian variables. -/
def Tame (F : (K → ℝ) × (I → Spin N) → ℝ) : Prop :=
  Continuous F ∧ ∃ A r : ℝ, 0 ≤ A ∧ 0 ≤ r ∧ ∀ p, |F p| ≤ A * Real.exp (r * ∑ i, |p.1 i|)

theorem integral_noise (c : K → ℝ) :
    ∫ g, Real.exp (∑ i, g i * c i) ∂noise K = Real.exp (∑ i, c i ^ 2 / 2) := by
  have h := PhaseDiagram.Quenched.integral_linearize (t := 1/2) (by norm_num) c
  rw [show (2 * (1/2) : ℝ) = 1 by norm_num, Real.sqrt_one] at h
  simp only [one_mul] at h
  rw [h, Finset.mul_sum]
  exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)

private theorem integrable_size (r : ℝ) :
    Integrable (fun g : K → ℝ => Real.exp (r * ∑ i, |g i|)) (noise K) := by
  have h1 : Integrable (fun x : ℝ => Real.exp (r * |x|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal r).add (integrable_exp_mul_gaussianReal (-r))).mono'
      (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    change _ ≤ Real.exp (r * x) + Real.exp (-r * x)
    rcases abs_cases x with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (-r * x)]
    · rw [mul_neg, ← neg_mul]
      linarith [Real.exp_pos (r * x)]
  have h := Integrable.fintype_prod (ι := K) (f := fun _ (x : ℝ) => Real.exp (r * |x|))
    (μ := fun _ => gaussianReal 0 1) fun _ => h1
  refine h.congr (.of_forall fun g => ?_)
  change ∏ i, Real.exp (r * |g i|) = Real.exp (r * ∑ i, |g i|)
  rw [← Real.exp_sum, Finset.mul_sum]

section Growth

variable {F G : (K → ℝ) × (I → Spin N) → ℝ}

theorem Tame.integrable [Fintype I] (h : Tame F) : Integrable F (base K I N) := by
  have _ := sfinite_spins I N
  have _ := sfinite_noise K
  obtain ⟨hc, A, r, _, _, hb⟩ := h
  refine (((integrable_size r).const_mul A).comp_fst (prior I N)).mono' hc.aestronglyMeasurable
    (.of_forall fun p => ?_)
  exact hb p

private theorem size_nonneg (p : (K → ℝ) × (I → Spin N)) : 0 ≤ ∑ i, |p.1 i| :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Tame.add (hF : Tame F) (hG : Tame G) : Tame fun p => F p + G p := by
  obtain ⟨hc, A, r, hA, hr, h⟩ := hF
  obtain ⟨hc', B, t, hB, ht, h'⟩ := hG
  refine ⟨hc.add hc', A + B, r + t, add_nonneg hA hB, add_nonneg hr ht, fun p => ?_⟩
  have h0 := size_nonneg p
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((h p).trans ?_) ((h' p).trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) h0)) hA
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hr) h0)) hB

theorem Tame.mul (hF : Tame F) (hG : Tame G) : Tame fun p => F p * G p := by
  obtain ⟨hc, A, r, hA, hr, h⟩ := hF
  obtain ⟨hc', B, t, hB, ht, h'⟩ := hG
  refine ⟨hc.mul hc', A * B, r + t, mul_nonneg hA hB, add_nonneg hr ht, fun p => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (h p) (h' p) (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)

theorem tame_of_bounded {A : ℝ} (hc : Continuous F) (h : ∀ p, |F p| ≤ A) : Tame F :=
  ⟨hc, |A|, 0, abs_nonneg _, le_rfl, fun p => by
    simpa using (h p).trans (le_abs_self A)⟩

theorem tame_const (t : ℝ) : Tame fun _ : (K → ℝ) × (I → Spin N) => t :=
  tame_of_bounded continuous_const fun _ => le_rfl

theorem Tame.const_mul (h : Tame F) (t : ℝ) : Tame fun p => t * F p := (tame_const t).mul h

theorem Tame.sub (hF : Tame F) (hG : Tame G) : Tame fun p => F p - G p := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hF.add (hG.const_mul (-1))

theorem tame_sum {J : Type} (S : Finset J) {F : J → (K → ℝ) × (I → Spin N) → ℝ}
    (h : ∀ j ∈ S, Tame (F j)) : Tame fun p => ∑ j ∈ S, F j p := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using tame_const (0:ℝ)
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem exists_bound {f : (I → Spin N) → ℝ} (hf : Continuous f) :
    ∃ M, 0 ≤ M ∧ ∀ σ, |f σ| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨|M|, abs_nonneg _, fun σ => (hM σ (Set.mem_univ _)).trans (le_abs_self _)⟩

theorem tame_spin {f : (I → Spin N) → ℝ} (hf : Continuous f) :
    Tame fun p : (K → ℝ) × (I → Spin N) => f p.2 := by
  obtain ⟨M, _, hM⟩ := exists_bound hf
  exact tame_of_bounded (hf.comp continuous_snd) fun p => hM p.2

theorem tame_noise (i : K) : Tame fun p : (K → ℝ) × (I → Spin N) => p.1 i := by
  refine ⟨(continuous_apply i).comp continuous_fst, 1, 1, zero_le_one, zero_le_one, fun p => ?_⟩
  rw [one_mul, one_mul]
  have h := Finset.single_le_sum (f := fun j => |p.1 j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)
  exact (h.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)

theorem tame_exp {c : K → (I → Spin N) → ℝ} (hc : ∀ i, Continuous (c i)) :
    Tame fun p : (K → ℝ) × (I → Spin N) => Real.exp (∑ i, p.1 i * c i p.2) := by
  choose M hM h using fun i => exists_bound (hc i)
  refine ⟨(continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((hc i).comp continuous_snd)).rexp, 1, ∑ i, M i, zero_le_one,
    Finset.sum_nonneg fun i _ => hM i, fun p => ?_⟩
  rw [Real.abs_exp, one_mul, Real.exp_le_exp, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((h i p.2).trans
    (Finset.single_le_sum (fun j _ => hM j) (Finset.mem_univ i))) (abs_nonneg _)

end Growth

/-- Integrate the Gaussian variables first. -/
theorem integral_gauss [Fintype I] {F : (I → Spin N) → ℝ} (hF : Continuous F)
    {c : K → (I → Spin N) → ℝ}
    (hc : ∀ i, Continuous (c i)) :
    ∫ p, F p.2 * Real.exp (∑ i, p.1 i * c i p.2) ∂base K I N =
      ∫ σ, F σ * Real.exp (∑ i, c i σ ^ 2 / 2) ∂prior I N := by
  have _ := sfinite_spins I N
  have _ := sfinite_noise K
  rw [integral_prod_symm _ ((tame_spin hF).mul (tame_exp hc)).integrable]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [integral_const_mul, integral_noise]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
