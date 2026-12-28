module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment.Difference
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! The variation bound is necessary for an integrable signed
moment sequence. The first differences at index zero converge to
zero when the scale variable is strictly positive almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment

open Filter MeasureTheory
open scoped Topology

variable {μ : Measure ℝ} {f r : ℝ → ℝ} {D : ℝ} {s : ℕ → ℝ}

def branch (μ : Measure ℝ) (r f : ℝ → ℝ) (j k : ℕ) :=
  ∫ E, r E ^ j * (1-r E)^k * f E ∂μ

private theorem bounded {r : ℝ} (hr : r ∈ Set.Ioc 0 1) (j k : ℕ) :
    r^j * (1-r)^k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (pow_nonneg hr.1.le _) (pow_nonneg (sub_nonneg.mpr hr.2) _),
    (mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hr.2) _)
      (pow_le_one₀ hr.1.le hr.2)).trans
      (pow_le_one₀ (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1.le))⟩

private theorem finite (hf : Integrable f μ) (hr : Measurable r)
    (h : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1) (j k : ℕ) :
    Integrable (fun E => r E ^ j * (1-r E)^k * f E) μ := by
  have ht : Measurable (fun E => r E ^ j * (1-r E)^k) := by fun_prop
  refine hf.norm.mono' (ht.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [h] with E he
  rw [norm_mul,Real.norm_of_nonneg (bounded he j k).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (bounded he j k).2

private theorem add (hf : Integrable f μ) (hr : Measurable r)
    (h : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1) (j k : ℕ) :
    branch μ r f (j+1) k + branch μ r f j (k+1) = branch μ r f j k := by
  rw [branch,branch,branch,← integral_add (finite hf hr h _ _) (finite hf hr h _ _)]
  exact integral_congr_ae (Eventually.of_forall fun E => by ring)

private theorem diff (hf : Integrable f μ) (hr : Measurable r)
    (h : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1) (hs : ∀ j, s j = ∫ E, r E ^ j * f E ∂μ)
    (j k : ℕ) : step s j k = branch μ r f j k := by
  induction k generalizing j with
  | zero =>
    change s j = _
    simp only [branch,pow_zero,mul_one,hs]
  | succ k ih =>
    rw [next,ih,ih,← add hf hr h j k,add_sub_cancel_left]

private theorem branch_bound (hf : Integrable f μ) (hr : Measurable r)
    (h : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1) (hs : ∀ j, s j = ∫ E, r E ^ j * f E ∂μ)
    (n j k : ℕ) : variation s n j k ≤ branch μ r (fun E => |f E|) j k := by
  induction n generalizing j k with
  | zero =>
    rw [variation,diff hf hr h hs,branch,branch]
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
    filter_upwards [h] with E he
    rw [abs_mul,abs_of_nonneg (bounded he j k).1]
  | succ n ih =>
    exact (add_le_add (ih (j+1) k) (ih j (k+1))).trans_eq (add hf.abs hr h j k)

theorem regular_of_integral (hf : Integrable f μ) (hr : Measurable r)
    (h : ∀ᵐ E ∂μ, r E ∈ Set.Ioc 0 1) (hd : (∫ E, |f E| ∂μ) ≤ D)
    (hs : ∀ j, s j = ∫ E, r E ^ j * f E ∂μ) : Regular s D := by
  constructor
  · intro n
    refine (branch_bound hf hr h hs n 0 0).trans ?_
    simpa only [branch,pow_zero,one_mul] using hd
  · have ht : Tendsto (fun k => branch μ r f 0 k) atTop (𝓝 (∫ _E, (0:ℝ) ∂μ)) := by
      unfold branch
      refine tendsto_integral_filter_of_dominated_convergence (fun E => ‖f E‖)
        (Eventually.of_forall fun k => (finite hf hr h 0 k).aestronglyMeasurable)
        ?_ hf.norm ?_
      · refine Eventually.of_forall fun k => ?_
        filter_upwards [h] with E he
        rw [norm_mul,Real.norm_of_nonneg (bounded he 0 k).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (bounded he 0 k).2
      · filter_upwards [h] with E he
        have hk := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr he.2)
          (sub_lt_self _ he.1)
        simpa only [pow_zero,one_mul,zero_mul] using hk.mul_const (f E)
    rw [integral_zero] at ht
    exact ht.congr fun k => (diff hf hr h hs 0 k).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Moment
end
