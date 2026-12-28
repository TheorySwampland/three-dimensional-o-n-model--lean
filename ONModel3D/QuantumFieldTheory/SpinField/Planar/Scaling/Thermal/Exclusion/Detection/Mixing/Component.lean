module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Estimate the excited part of an actual radial expansion by
orthogonality. Only summability of the given vector series is needed,
without a bound on the number of high modes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter Selection.Threshold
open scoped Topology InnerProductSpace

variable {P : Fiber} {χ : P.Charge} {α : ℝ}

def multiplier (k : ℕ) (e : ℝ) : ℝ := ((2:ℝ)^k)^(-e)

theorem multiplier_pos (k : ℕ) (e : ℝ) : 0 < multiplier k e := by
  unfold multiplier
  positivity

theorem multiplier_mono {a b : ℝ} (k : ℕ) (h : a ≤ b) :
    multiplier k b ≤ multiplier k a :=
  Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (neg_le_neg h)

/-- The expansion at the first radius and its subsequent doublings.
One charge is fixed, but the entire unbounded spectrum is allowed. -/
structure Component (P : Fiber) (χ : P.Charge) where
  mode : ℝ → P.E
  eigen : ∀ e, mode e ∈ level P.heat e
  own : ∀ e, P.project χ (mode e) = mode e
  state : ℕ → P.E
  expansion : ∀ k, HasSum (fun e => multiplier k e • mode e) (state k)

private theorem pythagoras (v : ℝ → P.E) (hv : ∀ e, v e ∈ level P.heat e)
    (S : Finset ℝ) : ‖∑ e ∈ S, v e‖ ^ 2 = ∑ e ∈ S, ‖v e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
  exact fun j _ hj => distinct (hv i) (hv j) hj.symm

theorem Component.initial (x : Component P χ) : HasSum x.mode (x.state 0) := by
  simpa only [multiplier,pow_zero,Real.one_rpow,one_smul] using x.expansion 0

theorem Component.exponent (x : Component P χ) (hg : Gap P χ α)
    {e : ℝ} (he : e ≠ P.bottom χ) (hv : x.mode e ≠ 0) : α ≤ e :=
  hg.lower ((P.bottom_le (χ := χ) (x.eigen e) (by rwa [x.own])).lt_of_ne he.symm)
    (x.eigen e) hv

private theorem partial_sum (x : Component P χ) (hg : Gap P χ α)
    (k : ℕ) (S : Finset ℝ) (hd : P.bottom χ ∈ S) :
    ‖(∑ e ∈ S, multiplier k e • x.mode e) -
      multiplier k (P.bottom χ) • x.mode (P.bottom χ)‖ ≤
      multiplier k α * ‖∑ e ∈ S, x.mode e‖ := by
  have hm := (multiplier_pos k α).le
  have hh (e : ℝ) : multiplier k e • x.mode e ∈ level P.heat e :=
    (level P.heat e).smul_mem _ (x.eigen e)
  refine le_of_sq_le_sq ?_ (mul_nonneg hm (norm_nonneg _))
  rw [← Finset.sum_erase_eq_sub hd,pythagoras _ hh,mul_pow,pythagoras _ x.eigen,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun e he => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => by positivity))
  by_cases hv : x.mode e = 0
  · simp [hv]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (multiplier_pos k e),mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (multiplier_pos k e).le
      (multiplier_mono k (x.exponent hg (Finset.mem_erase.mp he).1 hv)) 2) (sq_nonneg _)

theorem Component.tail (x : Component P χ) (hg : Gap P χ α) (k : ℕ) :
    ‖x.state k - multiplier k (P.bottom χ) • x.mode (P.bottom χ)‖ ≤
      multiplier k α * ‖x.state 0‖ := by
  have hu : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, multiplier k e • x.mode e)
      atTop (𝓝 (x.state k)) := x.expansion k
  have hv : Tendsto (fun S : Finset ℝ => ∑ e ∈ S, x.mode e)
      atTop (𝓝 (x.state 0)) := x.initial
  refine le_of_tendsto_of_tendsto ((hu.sub_const _).norm) (hv.norm.const_mul _) ?_
  filter_upwards [eventually_ge_atTop ({P.bottom χ} : Finset ℝ)] with S hS
  exact partial_sum x hg k S (hS (Finset.mem_singleton_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
