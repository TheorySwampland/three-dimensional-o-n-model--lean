module

public import Mathlib.Topology.UnitInterval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Discretize squared spin amplitudes on a finite product of intervals.
The finite approximations retain the product reference law for any
one-site marginal, including a marginal with atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid

open Filter MeasureTheory
open scoped unitInterval Topology

abbrev Grid (n : ℕ) := Fin (n+2)

def level (n : ℕ) (i : Grid n) : I :=
  ⟨(i.val : ℝ) / (n+1:ℝ),unitInterval.div_mem (by positivity) (by positivity)
    (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩

theorem monotone_level (n : ℕ) : Monotone (level n) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)

def index (n : ℕ) (x : I) : Grid n :=
  ⟨min ⌊(n+1:ℝ)*x.val⌋₊ (n+1),Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem measurable_index (n : ℕ) : Measurable (index n) :=
  (measurable_of_countable (fun k : ℕ => (⟨min k (n+1),Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Grid n))).comp ((measurable_const.mul measurable_subtypeVal).nat_floor)

theorem index_val (n : ℕ) (x : I) : (index n x).val = ⌊(n+1:ℝ)*x.val⌋₊ := by
  have h : (n+1:ℝ)*x.val ≤ ((n+1:ℕ):ℝ) := by
    push_cast
    exact mul_le_of_le_one_right (by positivity) x.property.2
  exact min_eq_left ((Nat.floor_mono h).trans_eq (Nat.floor_natCast _))

theorem tendsto_level (x : I) : Tendsto (fun n => level n (index n x)) atTop (𝓝 x) := by
  rw [tendsto_subtype_rng]
  have h (n : ℕ) : dist (level n (index n x)).val x.val ≤ 1 / (n+1:ℝ) := by
    have hn : 0 < (n+1:ℝ) := by positivity
    have hx := Nat.floor_le (mul_nonneg hn.le x.property.1)
    have hu := Nat.lt_floor_add_one ((n+1:ℝ)*x.val)
    rw [dist_comm,Real.dist_eq]
    simp only [level,index_val]
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' hn).mpr hx))]
    field_simp
    rw [mul_comm ((n:ℝ) + 1) x.val] at hu
    linarith
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) h tendsto_one_div_add_atTop_nhds_zero_nat

variable {V : Type} [Fintype V]

def gridLaw (μ : Measure I) (n : ℕ) : Measure (V → Grid n) :=
  Measure.pi fun _ => μ.map (index n)

instance (μ : Measure I) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (gridLaw (V := V) μ n) := by
  have : IsProbabilityMeasure (μ.map (index n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_index n).aemeasurable).mpr inferInstance
  unfold gridLaw
  infer_instance

theorem index_preserving (μ : Measure I) [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun x : V → I => index n ∘ x) (Measure.pi fun _ => μ) (gridLaw μ n) := by
  have : IsProbabilityMeasure (μ.map (index n)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_index n).aemeasurable).mpr inferInstance
  exact measurePreserving_pi _ _ (f := fun _ => index n) fun _ => ⟨measurable_index n,rfl⟩

theorem integral_limit (μ : Measure I) [IsProbabilityMeasure μ] {f : (V → I) → ℝ}
    (hf : Continuous f) :
    Tendsto (fun n => ∫ u, f (level n ∘ u) ∂gridLaw μ n) atTop
      (𝓝 (∫ x, f x ∂Measure.pi fun _ => μ)) := by
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let H (n : ℕ) (x : V → I) := f (level n ∘ (index n ∘ x))
  have hm (n : ℕ) : Measurable (H n) :=
    (measurable_of_countable (fun u : V → Grid n => f (level n ∘ u))).comp
      (index_preserving μ n).measurable
  have ht (x : V → I) : Tendsto (fun n => H n x) atTop (𝓝 (f x)) :=
    (hf.tendsto x).comp (tendsto_pi_nhds.mpr fun i => tendsto_level (x i))
  have h := tendsto_integral_filter_of_dominated_convergence (fun _ => D)
    (μ := Measure.pi fun _ : V => μ) (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => hD _ (Set.mem_univ _))
    (integrable_const _) (Eventually.of_forall ht)
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hp := index_preserving (V := V) μ n
  dsimp only
  rw [← hp.map_eq,integral_map hp.aemeasurable
    (measurable_of_countable (fun u : V → Grid n => f (level n ∘ u))).aestronglyMeasurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.AmplitudeGrid
end
