module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic.Linarith

/-! Uniform sums over the grid with spacing `1/(n+1)`, both ends included,
converge to the integral over the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.AmplitudeGrid (level monotone_level)
open scoped Classical unitInterval Topology

variable {V : Type} [Fintype V]

/-- The cell of width `1/(n+2)` that contains a point, as a grid index. -/
def cell (n : ℕ) (x : I) : Fin (n + 2) :=
  ⟨min ⌊(n + 2 : ℝ) * x.val⌋₊ (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem measurable_cell (n : ℕ) : Measurable (cell n) :=
  (measurable_of_countable (fun k : ℕ => (⟨min k (n + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (n + 2)))).comp ((measurable_const.mul measurable_subtypeVal).nat_floor)

theorem dist_cell (n : ℕ) (x : I) : |(level n (cell n x)).val - x.val| ≤ 1 / (n + 1 : ℝ) := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have h0 := x.property.1
  have h1 := x.property.2
  have hl := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ n + 2) h0)
  have hu := Nat.lt_floor_add_one ((n + 2 : ℝ) * x.val)
  have e : (level n (cell n x)).val - x.val =
      (((min ⌊(n + 2 : ℝ) * x.val⌋₊ (n + 1) : ℕ) : ℝ) - (n + 1) * x.val) / (n + 1) := by
    simp only [level, cell]
    field_simp
  rw [e, abs_div, abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  rw [abs_le]
  rcases le_total ⌊(n + 2 : ℝ) * x.val⌋₊ (n + 1) with h | h
  · rw [min_eq_left h]
    constructor <;> linarith
  · rw [min_eq_right h]
    have h' : ((n + 1 : ℕ) : ℝ) ≤ ⌊(n + 2 : ℝ) * x.val⌋₊ := Nat.cast_le.mpr h
    push_cast at h' ⊢
    constructor <;> nlinarith

theorem volume_cell (n : ℕ) (k : Fin (n + 2)) :
    (volume.map (cell n)) {k} = ENNReal.ofReal (1 / (n + 2 : ℝ)) := by
  have hn : 0 < (n + 2 : ℝ) := by positivity
  have hk : (k.val : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  let a : I := ⟨k.val / (n + 2 : ℝ), by positivity, by rw [div_le_one hn]; linarith⟩
  let b : I := ⟨(k.val + 1) / (n + 2 : ℝ), by positivity, by rw [div_le_one hn]; linarith⟩
  have hab : (b : ℝ) - a = 1 / (n + 2 : ℝ) := by
    simp only [a, b]
    field_simp
    ring
  rw [Measure.map_apply (measurable_cell n) (measurableSet_singleton k)]
  have hs : Set.Ico a b ⊆ cell n ⁻¹' {k} := by
    rintro x ⟨hx, hx'⟩
    have h1 : (k.val : ℝ) ≤ (n + 2) * x.val := by
      have : (k.val : ℝ) / (n + 2) ≤ x.val := hx
      rwa [div_le_iff₀' hn] at this
    have h2 : (n + 2) * x.val < (k.val : ℝ) + 1 := by
      have : x.val < ((k.val : ℝ) + 1) / (n + 2) := hx'
      rwa [lt_div_iff₀' hn] at this
    apply Fin.ext
    change min _ _ = k.val
    rw [(Nat.floor_eq_iff (mul_nonneg hn.le x.property.1)).mpr ⟨h1, h2⟩]
    exact min_eq_left (Nat.le_of_lt_succ k.isLt)
  have ht : cell n ⁻¹' {k} ⊆ Set.Icc a b := by
    intro x hx
    have hx' : min ⌊(n + 2 : ℝ) * x.val⌋₊ (n + 1) = k.val := congrArg Fin.val hx
    have hx1 := x.property.2
    constructor
    · change (k.val : ℝ) / (n + 2) ≤ x.val
      rw [div_le_iff₀' hn]
      exact (Nat.cast_le.mpr (hx'.symm.le.trans (min_le_left _ _))).trans
        (Nat.floor_le (mul_nonneg hn.le x.property.1))
    · change x.val ≤ ((k.val : ℝ) + 1) / (n + 2)
      rw [le_div_iff₀' hn]
      rcases min_choice ⌊(n + 2 : ℝ) * x.val⌋₊ (n + 1) with h | h
      · rw [h] at hx'
        rw [← hx']
        exact (Nat.lt_floor_add_one _).le
      · rw [h] at hx'
        rw [← hx']
        push_cast
        nlinarith
  refine le_antisymm ((measure_mono ht).trans_eq ?_) ((Eq.symm ?_).trans_le (measure_mono hs))
  · rw [unitInterval.volume_Icc, hab]
  · rw [unitInterval.volume_Ico, hab]

/-- The uniform average over the grid. -/
def gridMean (n : ℕ) (f : (V → I) → ℝ) : ℝ :=
  (∑ u : V → Fin (n + 2), f (level n ∘ u)) / (n + 2 : ℝ) ^ Fintype.card V

theorem gridMean_eq (n : ℕ) (f : (V → I) → ℝ) :
    ∫ x : V → I, f (level n ∘ (cell n ∘ x)) = gridMean n f := by
  have hp : IsProbabilityMeasure ((volume : Measure I).map (cell n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_cell n).aemeasurable).mpr inferInstance
  have hm : MeasurePreserving (fun x : V → I => cell n ∘ x) volume
      (Measure.pi fun _ : V => (volume : Measure I).map (cell n)) :=
    measurePreserving_pi _ _ (f := fun _ => cell n) fun _ => ⟨measurable_cell n, rfl⟩
  have hf : Measurable fun u : V → Fin (n + 2) => f (level n ∘ u) := measurable_of_countable _
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable, hm.map_eq,
    integral_fintype Integrable.of_finite, gridMean, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have hc := ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (n + 2 : ℝ))
  simp only [volume_cell, hc, Finset.prod_const, Finset.card_univ, smul_eq_mul]
  rw [one_div, inv_pow, mul_comm, div_eq_mul_inv]

theorem tendsto_gridMean {f : (V → I) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => gridMean n f) atTop (𝓝 (∫ x, f x)) := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hl (x : I) : Tendsto (fun n => level n (cell n x)) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => dist_cell n x)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simp only [← gridMean_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => hD _ (Set.mem_univ _))
    (integrable_const _) (Eventually.of_forall fun x => (hf.tendsto x).comp
      (tendsto_pi_nhds.mpr fun i => hl (x i)))
  exact ((measurable_of_countable (fun u : V → Fin (n + 2) => f (level n ∘ u))).comp
    (measurable_pi_iff.mpr fun i => (measurable_cell n).comp
      (measurable_pi_apply i))).aestronglyMeasurable

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
