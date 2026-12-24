module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Average
public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Gap
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Rare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The average of the heights over a tile is rarely below half of its mean. The
probability is smaller than every power of the scale, continuity/road.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Frozen (IsSignal rows meanSum)
open Stiffness.Geometry (cube mem_cube)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Classical

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem rows_cube_le (a : Site) {R : ℕ} (hR : 1 ≤ R) : rows (cube a R) ≤ 242 * (R:ℝ) ^ 5 := by
  have h (u : Site) (hu : u ∈ cube a R) : ∑ v ∈ cube a R, (1 + dist u v)⁻¹ ≤ 242 * (R:ℝ) ^ 2 := by
    have h1 := Scalar.SpreadAt.leaf (p := u) (c := u) hR (by rw [dist_self]; positivity)
    have h2 := h1.energy u (Scalar.center_mem_cells R (Finset.mem_singleton_self u))
    have h3 : cube a R ⊆ Scalar.cells R {u} := fun v hv => by
      refine Scalar.cell_subset (Finset.mem_singleton_self u) (Geometry.mem_move_box.mpr fun j => ?_)
      have h4 := mem_cube.mp hu j
      have h5 := mem_cube.mp hv j
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun v _ _ => by positivity).trans (h2.trans ?_)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    norm_num [Scalar.spreadEnergy]
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [card_cube, nsmul_eq_mul]
  push_cast
  ring

/-- The average of the heights over a tile. -/
def level (β : ℝ) (E : Axes N) (a : Site) (R : ℕ) (η : SpinConfiguration N) : ℝ :=
  Geometry.mean (cube a R) (height β 0 (amplitude E.p η))

theorem measurable_level (hβ : 0 ≤ β) (E : Axes N) (a : Site) (R : ℕ) : Measurable (level β E a R) :=
  (Finset.measurable_fun_sum _ fun x _ => measurable_height' hβ E.p x).div_const _

theorem exists_low_level (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R → ∀ a : Site, (shade E ν).toMeasure.real
      {η | level β E a R η ≤ ⟪E.p, magnetization ν⟫_ℝ / 2} ≤ C / (R:ℝ) ^ k := by
  let m := ⟪E.p, magnetization ν⟫_ℝ
  have hm : 0 < m := ha.positive
  obtain ⟨K, hK, hs⟩ := Retain.phase_signal hβ hν (u := Local.axisP E) ha.positive
  let θ := m / (4 * 242 * K)
  have hθ : 0 < θ := by positivity
  let c := θ * m / 4
  have hc : 0 < c := by positivity
  refine ⟨k.factorial / c ^ k, by positivity, fun R hR a => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hcard : ((cube a R).card : ℝ) = (R:ℝ) ^ 3 := by
    rw [card_cube]
    push_cast
    rfl
  let A : Set (SpinConfiguration N) := {η | level β E a R η ≤ m / 2}
  have hA : MeasurableSet A := measurableSet_le (measurable_level hβ.le E a R) measurable_const
  have h1 : (shade E ν).toMeasure.real A = ν.toMeasure.real A := Retain.shade_real hA fun σ => by
    simp only [A, Set.mem_ofPred_eq, level, amplitude_p_cover]
  have h2 := hs.mean_le hβ.le (cube a R) (t := θ / (R:ℝ) ^ 2) (by positivity)
  have h3 (σ : SpinConfiguration N) : σ ∈ A ↔
      meanSum β 0 (amplitude E.p σ) (cube a R) m ≤ -((cube a R).card * (m / 2)) := by
    rw [Retain.meanSum_eq]
    change (∑ x ∈ cube a R, height β 0 (amplitude E.p σ) x) / (cube a R).card ≤ m / 2 ↔ _
    rw [hcard, div_le_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have h4 : ν.toMeasure.real A = ∫ σ, (if meanSum β 0 (amplitude E.p σ) (cube a R) m ≤
      -((cube a R).card * (m / 2)) then (1:ℝ) else 0) ∂ν.toMeasure := by
    rw [← integral_indicator_one hA]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    by_cases h : σ ∈ A
    · rw [Set.indicator_of_mem h]
      exact (ite_eq_left ((h3 σ).mp h)).symm
    · rw [Set.indicator_of_notMem h]
      exact (ite_eq_right fun h' => h ((h3 σ).mpr h')).symm
  change (shade E ν).toMeasure.real A ≤ _
  rw [h1, h4]
  refine h2.trans ?_
  have h5 : -(θ / (R:ℝ) ^ 2 * ((cube a R).card * (m / 2))) + K * (θ / (R:ℝ) ^ 2) ^ 2 * rows (cube a R) ≤
      -(c * R) := by
    have h6 := mul_le_mul_of_nonneg_left (rows_cube_le a hR)
      (by positivity : 0 ≤ K * (θ / (R:ℝ) ^ 2) ^ 2)
    have h7 : K * (θ / (R:ℝ) ^ 2) ^ 2 * (242 * (R:ℝ) ^ 5) = 242 * K * θ * θ * R := by
      field_simp
    have h8 : 242 * K * θ = m / 4 := by
      simp only [θ]
      field_simp
    rw [h7, h8] at h6
    have h9 : θ / (R:ℝ) ^ 2 * ((cube a R).card * (m / 2)) = θ * m / 2 * R := by
      rw [hcard]
      field_simp
    rw [h9]
    simp only [c]
    linarith
  refine (Real.exp_le_exp.mpr h5).trans ?_
  have h6 := Real.pow_div_factorial_le_exp (c * R) (by positivity) k
  rw [Real.exp_neg, div_div, ← mul_pow]
  rw [← inv_div]
  exact inv_anti₀ (by positivity) h6

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
