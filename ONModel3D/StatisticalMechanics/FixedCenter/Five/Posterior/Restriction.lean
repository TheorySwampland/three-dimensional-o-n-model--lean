module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Plan
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalized restrictions in the passage from a compact box to all of space
in `centerstep/heat.md`. The two normalizing factors cancel in the lattice condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open Filter MeasureTheory ProbabilityTheory Transport Set
open scoped Topology

section Exhaustion

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
  {μ : Measure A} [IsProbabilityMeasure μ] {K : ℕ → Set A}

theorem tendsto_conditional (hk : ∀ n, MeasurableSet (K n)) (hm : Monotone K)
    (hu : (⋃ n, K n) = univ) (hp : ∀ n, μ (K n) ≠ 0) :
    Tendsto (β := ProbabilityMeasure A) (fun n => (⟨ProbabilityTheory.cond μ (K n), cond_isProbabilityMeasure (hp n)⟩ :
      ProbabilityMeasure A)) atTop (𝓝 (⟨μ, inferInstance⟩ : ProbabilityMeasure A)) := by
  have hw := tendsto_setIntegral_of_monotone hk hm
    (show IntegrableOn (fun _ => (1 : ℝ)) (⋃ n, K n) μ from (integrable_const _).integrableOn)
  simp only [hu, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    measure_univ, ENNReal.toReal_one] at hw
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf := tendsto_setIntegral_of_monotone hk hm (f.integrable μ).integrableOn
  rw [hu, setIntegral_univ] at hf
  change Tendsto (fun n => ∫ x, f x ∂ProbabilityTheory.cond μ (K n)) atTop (𝓝 (∫ x, f x ∂μ))
  simp only [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  simpa only [inv_one, one_mul] using (hw.inv₀ one_ne_zero).mul hf

end Exhaustion

variable {ι : Type} [Fintype ι] {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)}
local notation "E" => (ι → ℝ)

/-- A box with radius `n+1`, nondegenerate even at the first step. -/
def truncation (ι : Type) (n : ℕ) : Set (ι → ℝ) :=
  Icc (fun _ => -((n : ℝ) + 1)) (fun _ => (n : ℝ) + 1)

theorem measurableSet_truncation (n : ℕ) : MeasurableSet (truncation ι n) :=
  measurableSet_Icc

omit [Fintype ι] in
theorem monotone_truncation (ι : Type) : Monotone (truncation ι) := by
  intro m n h
  have he : (m : ℝ) + 1 ≤ n + 1 := add_le_add_left (by exact_mod_cast h : (m : ℝ) ≤ n) _
  exact Icc_subset_Icc (fun _ => neg_le_neg he) (fun _ => he)

theorem iUnion_truncation (ι : Type) [Fintype ι] : (⋃ n, truncation ι n) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  have hc (i : ι) : |x i| ≤ (n : ℝ) + 1 :=
    (norm_le_pi_norm x i).trans (hn.trans (le_add_of_nonneg_right zero_le_one))
  exact mem_iUnion.mpr ⟨n, fun i => (abs_le.mp (hc i)).1, fun i => (abs_le.mp (hc i)).2⟩

theorem truncation_ne_zero (hp : HasDensity univ p μ) (n : ℕ) : μ (truncation ι n) ≠ 0 := by
  have h : volume ≪ μ := by
    rw [hp.eq, Measure.restrict_univ]
    exact withDensity_absolutelyContinuous'
      (continuousOn_univ.mp hp.continuousOn).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp.pos x (mem_univ _))).ne')
  refine fun he => ?_
  have hl : volume (truncation ι n) ≠ 0 := by
    rw [truncation, Real.volume_Icc_pi]
    refine Finset.prod_ne_zero_iff.mpr fun _ _ => (ENNReal.ofReal_pos.mpr ?_).ne'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact hl (h he)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def truncateLaw (hp : HasDensity univ p μ) (n : ℕ) : ProbabilityMeasure E :=
  ⟨ProbabilityTheory.cond μ (truncation ι n), cond_isProbabilityMeasure (truncation_ne_zero hp n)⟩

theorem tendsto_truncateLaw (hp : HasDensity univ p μ) :
    Tendsto (truncateLaw hp) atTop (𝓝 ⟨μ, inferInstance⟩) :=
  tendsto_conditional measurableSet_truncation (monotone_truncation ι) (iUnion_truncation ι)
    (truncation_ne_zero hp)

def truncateDensity (p : E → ℝ) (μ : Measure E) (n : ℕ) (x : E) : ℝ :=
  ((μ (truncation ι n))⁻¹).toReal * p x

theorem truncate_density (hp : HasDensity univ p μ) (n : ℕ) :
    HasDensity (truncation ι n) (truncateDensity p μ n) (truncateLaw hp n).toMeasure := by
  let K := truncation ι n
  have hc := continuousOn_univ.mp hp.continuousOn
  have hz : (μ K)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (truncation_ne_zero hp n)
  have hi : 0 < ((μ K)⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) hz
  refine ⟨(hc.const_mul _).continuousOn, fun x _ => mul_pos hi (hp.pos x (mem_univ _)), ?_⟩
  have hr : μ.restrict K = (volume.restrict K).withDensity (fun x => ENNReal.ofReal (p x)) := by
    rw [hp.eq, Measure.restrict_univ, restrict_withDensity (measurableSet_truncation n)]
  change (μ K)⁻¹ • μ.restrict K = _
  rw [hr, ← withDensity_smul _ hc.measurable.ennreal_ofReal]
  refine congrArg _ (funext fun x => ?_)
  change (μ K)⁻¹ * ENNReal.ofReal (p x) = ENNReal.ofReal (((μ K)⁻¹).toReal * p x)
  rw [ENNReal.ofReal_mul hi.le, ENNReal.ofReal_toReal hz]

omit [Fintype ι] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem truncate_cross (μ ν : Measure E) (h : Cross univ p q) (n : ℕ) :
    Cross (truncation ι n) (truncateDensity p μ n) (truncateDensity q ν n) := by
  intro x _ y _
  unfold truncateDensity
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (h x (mem_univ _) y (mem_univ _)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
