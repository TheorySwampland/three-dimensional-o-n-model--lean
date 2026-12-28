module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Difference
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the positive Hausdorff theorem to the two parts of the
signed sequence. The high differences at index zero read exactly
the endpoint mass, so the two possible endpoint atoms cancel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (exists_hausdorff_moments)
open scoped Topology

abbrev Segment := Set.Icc (0:ℝ) 1

def moments (μ : Measure Segment) (j : ℕ) := ∫ x, x.val ^ j ∂μ

def indicator (x : Segment) : ℝ := if x.val = 0 then 1 else 0

def atom (μ : Measure Segment) := ∫ x, indicator x ∂μ

theorem step_sub (u v : ℕ → ℝ) (j k : ℕ) :
    step (u - v) j k = step u j k - step v j k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [next,ih,ih,next u,next v]
    ring

variable (μ : Measure Segment) [IsFiniteMeasure μ]

theorem step_moment (j k : ℕ) :
    step (moments μ) j k = ∫ x, x.val ^ j * (1-x.val)^k ∂μ := by
  have hi (j k : ℕ) : Integrable (fun x : Segment => x.val ^ j * (1-x.val)^k) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  induction k generalizing j with
  | zero => simp only [pow_zero,mul_one]; rfl
  | succ k ih =>
    rw [next,ih,ih,← integral_sub (hi _ _) (hi _ _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pow_succ]
    ring

theorem atom_limit : Tendsto (step (moments μ) 0) atTop (𝓝 (atom μ)) := by
  have ht : Tendsto (fun n : ℕ => ∫ x, (1-x.val)^n ∂μ) atTop (𝓝 (atom μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (Eventually.of_forall fun n => (show Continuous (fun x : Segment => (1-x.val)^n)
        from by fun_prop).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
      have hx := sub_nonneg.mpr x.property.2
      rw [Real.norm_of_nonneg (pow_nonneg hx n)]
      exact pow_le_one₀ hx (sub_le_self _ x.property.1)
    · refine Eventually.of_forall fun x => ?_
      by_cases hx : x.val = 0
      · simp only [hx,sub_zero,one_pow,indicator]
        exact tendsto_const_nhds
      · rw [indicator,ite_eq_right hx]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr x.property.2)
          (sub_lt_self _ (lt_of_le_of_ne x.property.1 (Ne.symm hx)))
  exact ht.congr fun k => by rw [step_moment]; simp only [pow_zero,one_mul]

theorem Regular.measures {s : ℕ → ℝ} {D : ℝ} (h : Regular s D) :
    ∃ μ ν : FiniteMeasure Segment,
      (μ : Measure Segment).real Set.univ + (ν : Measure Segment).real Set.univ ≤ D ∧
      (∀ j, moments μ j - moments ν j = s j) ∧ atom μ = atom ν := by
  obtain ⟨μ,hμ⟩ := exists_hausdorff_moments _ (h.1.complete 1 (by norm_num))
  obtain ⟨ν,hν⟩ := exists_hausdorff_moments _ (h.1.complete (-1) (by norm_num))
  have he (j) : moments μ j - moments ν j = s j := by
    rw [moments,moments,hμ,hν,part,part]
    ring
  refine ⟨μ,ν,?_,he,?_⟩
  · have hm : (μ : Measure Segment).real Set.univ = part s 1 0 := by
      simpa only [pow_zero,integral_const,smul_eq_mul,mul_one] using hμ 0
    have hn : (ν : Measure Segment).real Set.univ = part s (-1) 0 := by
      simpa only [pow_zero,integral_const,smul_eq_mul,mul_one] using hν 0
    rw [hm,hn,part,part]
    linarith only [(h.1.bounds 0 0).2]
  · have hu : moments μ - moments ν = s := funext he
    refine sub_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq
      ((atom_limit μ).sub (atom_limit ν)) h.2 (Eventually.of_forall fun n => ?_))
    exact (step_sub (moments μ) (moments ν) 0 n).symm.trans
      (congrArg (fun a => step a 0 n) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
