module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series.Acceleration

/-! Sampling the normalized finite velocity at cube-root times
introduces a summable error in the signed increments. Its total
corrects the constant of integration. No absolute summability of
the signed velocity series is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series

open Critical NonGaussian MeasureTheory Filter Set
open Speed (spacing error)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {v : ℝ → ℝ}

def term (v : ℝ → ℝ) (j : ℕ) : ℝ := gap j * v (time j)

def total (v : ℝ → ℝ) (N : ℕ) : ℝ := ∑ j ∈ Finset.range N, term v j

def defect (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (i : Separate.Test) (v : ℝ → ℝ) (j : ℕ) : ℝ :=
  read ν S p i (time (j + 1)) - read ν S p i (time j) - term v j

def constant (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (i : Separate.Test) (v : ℝ → ℝ) : ℝ :=
  read ν S p i (time 0) + ∑' j, defect ν S p i v j

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test)
include hν hS hp

theorem interpolation :
    Tendsto (fun t => read ν S p i t - read ν S p i (time (index t))) atTop (𝓝 0) := by
  let G := read ν S p i
  obtain ⟨K, hK, hk⟩ := Normalize.bounded hν hS hp i
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_hasDerivAt hν hS hp).and hk)
  have hu := tendsto_time.comp tendsto_index
  have hc := (tendsto_gap.comp tendsto_index).const_mul K
  rw [mul_zero] at hc
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hc
  filter_upwards [hu.eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ)] with t ht ht'
  obtain ⟨hl, hr⟩ := bracket ht'
  have hd (x) (hx : x ∈ Icc (time (index t)) t) : HasDerivAt G (deriv G x) x :=
    ((hT x (ht.trans hx.1)).1 i).differentiableAt.hasDerivAt
  have hb := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (hT x (ht.trans hx.1)).2) t ⟨hl, le_rfl⟩
  rw [Function.comp_apply, ← Real.norm_eq_abs]
  exact hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.le _) hK)

def Approximates (G v : ℝ → ℝ) : Prop :=
  ∃ ξ σ D : ℝ, 0 < ξ ∧ 0 < σ ∧ 0 ≤ D ∧ ∀ᶠ t in atTop, |deriv G t - v t| ≤ D * error ξ t ^ σ

variable (hv : Approximates (read ν S p i) v)
include hv

theorem summable_defect : Summable (defect ν S p i v) := by
  let G := read ν S p i
  obtain ⟨C, _, hc⟩ := taylor hν hS hp i
  obtain ⟨ξ, σ, D, hξ, hσ, _, hd⟩ := hv
  apply ((summable_gap_sq.mul_left C).add ((summable_error hξ hσ).mul_left D)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_time.eventually hc, tendsto_time.eventually hd,
    tendsto_gap.eventually_le_const zero_lt_one] with j hj he hgap
  have ht := hj _ (increasing (Nat.lt_succ_self j)).le
  rw [Real.norm_eq_abs, defect]
  refine (abs_sub_le _ (gap j * deriv G (time j)) _).trans (add_le_add ht ?_)
  rw [term, ← mul_sub, abs_mul, abs_of_pos (gap_pos j)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hgap).trans he

theorem sampled :
    Tendsto (fun N => read ν S p i (time N) - total v N)
      atTop (𝓝 (constant ν S p i v)) := by
  have ht := (summable_defect hν hS hp i hv).hasSum.tendsto_sum_nat
  refine (ht.const_add (read ν S p i (time 0))).congr fun N => ?_
  unfold defect total
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => read ν S p i (time j))]
  ring

theorem asymptotic :
    Tendsto (fun t => read ν S p i t - total v (index t))
      atTop (𝓝 (constant ν S p i v)) := by
  have hs := (sampled hν hS hp i hv).comp tendsto_index
  have hi := interpolation hν hS hp i
  simpa only [Function.comp_apply, sub_add_sub_cancel, zero_add] using hi.add hs

theorem convergence :
    (∃ b : ℝ, Tendsto (total v) atTop (𝓝 b)) ↔
      ∃ c : ℝ, Tendsto (read ν S p i) atTop (𝓝 c) := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨constant ν S p i v + b, ?_⟩
    have ht := asymptotic hν hS hp i hv
    simpa only [Function.comp_apply, sub_add_cancel] using ht.add (hb.comp tendsto_index)
  rintro ⟨c, hc⟩
  refine ⟨c - constant ν S p i v, ?_⟩
  have ht := sampled hν hS hp i hv
  simpa only [Function.comp_apply, sub_sub_cancel] using (hc.comp tendsto_time).sub ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series
end
