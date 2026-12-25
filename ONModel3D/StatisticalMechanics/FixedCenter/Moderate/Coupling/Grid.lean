module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Equal weights on the upper end points of the cells of a uniform grid approximate
the Lebesgue measure of the unit cube. The first grid point is not zero, so that
factors between grid points are meaningful. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling

open Filter MeasureTheory
open scoped unitInterval Topology

/-- The upper end point of a cell. -/
def upper (n : ℕ) (k : Fin (n+1)) : I :=
  ⟨(k.val + 1 : ℝ) / (n + 1), unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast k.isLt)⟩

theorem upper_val (n : ℕ) (k : Fin (n+1)) : (upper n k).val = (k.val + 1 : ℝ) / (n + 1) := rfl

/-- The lower end point of a cell. -/
def lower (n : ℕ) (k : Fin (n+1)) : I :=
  ⟨(k.val : ℝ) / (n + 1), unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast k.isLt.le)⟩

theorem monotone_upper (n : ℕ) : Monotone (upper n) := fun i j h =>
  div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) 1) (by positivity)

/-- The cell of a point. -/
def cell (n : ℕ) (s : I) : Fin (n+1) :=
  ⟨⌈(n + 1 : ℝ) * s.val⌉₊ - 1, by
    have h : ⌈(n + 1 : ℝ) * s.val⌉₊ ≤ n + 1 := Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_of_le_one_right (by positivity) s.property.2)
    omega⟩

theorem measurable_cell (n : ℕ) : Measurable (cell n) := by
  refine measurable_to_countable' fun k => ?_
  have h : cell n ⁻¹' {k} = (fun s : I => ⌈(n + 1 : ℝ) * s.val⌉₊) ⁻¹' {m | m - 1 = k.val} := by
    ext s
    simp [cell, Fin.ext_iff]
  rw [h]
  have hm : Measurable fun s : I => (n + 1 : ℝ) * s.val := measurable_const.mul measurable_subtypeVal
  exact hm.nat_ceil (Set.to_countable _).measurableSet

theorem cell_eq {n : ℕ} {s : I} (hs : 0 < s.val) (k : Fin (n+1)) :
    cell n s = k ↔ s ∈ Set.Ioc (lower n k) (upper n k) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  have hc : 0 < ⌈(n + 1 : ℝ) * s.val⌉₊ := Nat.ceil_pos.mpr (mul_pos hn hs)
  rw [Fin.ext_iff, cell, Set.mem_Ioc, ← Subtype.coe_lt_coe, ← Subtype.coe_le_coe, lower, upper,
    div_lt_iff₀ hn, le_div_iff₀ hn]
  have h := Nat.ceil_eq_iff (n := k.val + 1) (a := (n + 1 : ℝ) * s.val) (Nat.succ_ne_zero _)
  rw [Nat.add_sub_cancel, Nat.cast_succ] at h
  rw [mul_comm s.val, ← h]
  simp only
  omega

theorem volume_cell (n : ℕ) (k : Fin (n+1)) :
    volume.real (cell n ⁻¹' {k}) = ((n : ℝ) + 1)⁻¹ := by
  have h0 : ∀ᵐ s : I, 0 < s.val := by
    have : (volume : Measure I) {0} = 0 := measure_singleton _
    filter_upwards [compl_mem_ae_iff.mpr this] with s hs
    exact lt_of_le_of_ne s.property.1 fun h => hs (Subtype.ext h.symm)
  have h1 : cell n ⁻¹' {k} =ᵐ[volume] Set.Ioc (lower n k) (upper n k) := by
    filter_upwards [h0] with s hs
    exact cell_eq hs k
  have h2 : (0:ℝ) ≤ (upper n k).val - (lower n k).val := by
    simp only [upper, lower, ← sub_div, add_sub_cancel_left]
    positivity
  rw [measureReal_congr h1, measureReal_def, unitInterval.volume_Ioc, ENNReal.toReal_ofReal h2]
  simp only [upper, lower]
  field_simp
  ring

theorem tendsto_upper (s : I) : Tendsto (fun n => upper n (cell n s)) atTop (𝓝 s) := by
  rw [tendsto_subtype_rng]
  have h (n : ℕ) : dist (upper n (cell n s)).val s.val ≤ 1 / (n + 1 : ℝ) := by
    have hn : (0:ℝ) < n + 1 := by positivity
    rcases s.property.1.eq_or_lt with h0 | h0
    · have h1 : (cell n s).val = 0 := by simp [cell, ← h0]
      rw [upper_val, h1, ← h0, Real.dist_eq, sub_zero, Nat.cast_zero, zero_add,
        abs_of_pos (by positivity)]
    · obtain ⟨h1,h2⟩ := (cell_eq h0 (cell n s)).mp rfl
      have h3 : (lower n (cell n s)).val < s.val := h1
      have h4 : s.val ≤ (upper n (cell n s)).val := h2
      have h5 : (upper n (cell n s)).val = (lower n (cell n s)).val + 1 / (n + 1 : ℝ) := by
        simp only [upper, lower, add_div]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h4)]
      linarith
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) h tendsto_one_div_add_atTop_nhds_zero_nat)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The average over the grid. -/
def gridMean (n : ℕ) (f : (V → I) → ℝ) : ℝ :=
  (((n : ℝ) + 1)⁻¹) ^ Fintype.card V * ∑ x : V → Fin (n+1), f fun i => upper n (x i)

theorem gridMean_eq (n : ℕ) (f : (V → I) → ℝ) :
    gridMean n f = ∫ x : V → I, f fun i => upper n (cell n (x i)) := by
  let μ : Measure (Fin (n+1)) := volume.map (cell n)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cell n).aemeasurable).mpr inferInstance
  have hp : MeasurePreserving (fun x : V → I => fun i => cell n (x i)) volume
      (Measure.pi fun _ => μ) :=
    measurePreserving_pi _ _ (f := fun _ => cell n) fun _ => ⟨measurable_cell n,rfl⟩
  have hg : Measurable fun x : V → Fin (n+1) => f fun i => upper n (x i) :=
    measurable_of_countable _
  have h1 : ∫ x : V → I, f (fun i => upper n (cell n (x i))) =
      ∫ x, f (fun i => upper n (x i)) ∂Measure.pi fun _ : V => μ := by
    rw [← hp.map_eq, integral_map hp.aemeasurable hg.aestronglyMeasurable]
  rw [h1, integral_fintype Integrable.of_finite, gridMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul]
  refine congrArg (· * _) ?_
  have hs (i : V) : μ.real {x i} = ((n : ℝ) + 1)⁻¹ := by
    rw [measureReal_def, Measure.map_apply (measurable_cell n) (measurableSet_singleton _)]
    exact volume_cell n (x i)
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, hs, Finset.prod_const, Finset.card_univ]

theorem tendsto_gridMean {f : (V → I) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => gridMean n f) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  simp only [gridMean_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => D) (fun n => ?_) (integrable_const _)
    (fun n => ae_of_all _ fun x => hD _ (Set.mem_univ _)) (ae_of_all _ fun x => ?_)
  · have h1 : Measurable fun x : V → Fin (n+1) => f fun i => upper n (x i) :=
      measurable_of_countable _
    have h2 : Measurable fun (x : V → I) (i : V) => cell n (x i) :=
      Measurable.of_eval fun i => (measurable_cell n).comp (measurable_pi_apply i)
    exact (h1.comp h2).aestronglyMeasurable
  · exact (hf.tendsto x).comp (tendsto_pi_nhds.mpr fun i => tendsto_upper (x i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling
end
