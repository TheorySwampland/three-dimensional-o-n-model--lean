module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Lock
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A power rate for the concentration of one spin under a strong field,
ising-ii/center.md, lines 37–44. A partition of the sphere into small cells
and rotation invariance bound the partition function from below -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter PhaseDiagram
open LayerBridge.Capacity (deviation continuous_deviation deviation_nonneg lock)
open PhaseDiagram.Length (pole norm_pole inner_pole)
open scoped InnerProductSpace

variable {N : ℕ+}


private theorem continuous_coord (j : Fin N) : Continuous fun z : Spin N => z.val j :=
  (EuclideanSpace.proj j).continuous.comp continuous_subtypeVal

private theorem integrable_spin {f : Spin N → ℝ} (hf : Continuous f) : Integrable f (sphereLaw N) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The single-spin partition function. -/
def sole (j : Fin N) (M : ℝ) : ℝ := ∫ z : Spin N, Real.exp (M * z.val j) ∂sphereLaw N

theorem sole_pos (j : Fin N) (M : ℝ) : 0 < sole j M :=
  integral_exp_pos (integrable_spin ((continuous_coord j).const_mul M).rexp)

theorem integral_direction (j : Fin N) (M : ℝ) (w : Spin N) :
    ∫ z : Spin N, Real.exp (M * ⟪w.val, z.val⟫_ℝ) ∂sphereLaw N = sole j M := by
  have hn : ‖w.val‖ = ‖(pole j : SpinSpace N)‖ := by rw [norm_eq_of_mem_sphere, norm_pole]
  let U := (ℝ ∙ (w.val - pole j))ᗮ.reflection
  have hU : U w.val = pole j := Submodule.reflection_sub hn
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun z : Spin N => Real.exp (M * z.val j))
  rw [sole, ← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  congr 2
  change ⟪w.val, z.val⟫_ℝ = U z.val j
  rw [← U.inner_map_map, hU, inner_pole]

/-- The number of a cell of side `1/m`. -/
private def cell (m : ℕ) (z : Spin N) (k : Fin N) : Fin (2 * m + 1) :=
  ⟨⌊(z.val k + 1) * m⌋₊, by
    have h := abs_le.mp ((PiLp.norm_apply_le z.val k).trans_eq (norm_eq_of_mem_sphere z))
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith only [h.2]) (Nat.cast_nonneg _)⟩

private theorem measurable_cell (m : ℕ) : Measurable (cell (N := N) m) := by
  refine Measurable.of_eval fun k => ?_
  have h : Measurable fun z : Spin N => ⌊(z.val k + 1) * m⌋₊ :=
    Nat.measurable_floor.comp (((continuous_coord k).add continuous_const).mul
      continuous_const).measurable
  exact measurable_to_countable' fun x => by
    have hx : (fun z : Spin N => cell m z k) ⁻¹' {x} =
        (fun z : Spin N => ⌊(z.val k + 1) * m⌋₊) ⁻¹' {x.val} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, cell, Fin.ext_iff]
    rw [hx]
    exact h (measurableSet_singleton _)

private theorem dist_cell {m : ℕ} (hm : 0 < m) {z w : Spin N} (h : cell m z = cell m w) :
    ‖w.val - z.val‖^2 ≤ N / (m : ℝ)^2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk (k : Fin N) : (w.val k - z.val k)^2 ≤ 1 / (m : ℝ)^2 := by
    have h1 : ⌊(z.val k + 1) * m⌋₊ = ⌊(w.val k + 1) * m⌋₊ :=
      congrArg Fin.val (congrFun h k)
    have h0 (y : Spin N) : 0 ≤ (y.val k + 1) * (m : ℝ) := by
      have hy := abs_le.mp ((PiLp.norm_apply_le y.val k).trans_eq (norm_eq_of_mem_sphere y))
      exact mul_nonneg (by linarith only [hy.1]) hm'.le
    have h2 := Nat.floor_le (h0 z)
    have h3 := Nat.lt_floor_add_one ((z.val k + 1) * (m : ℝ))
    have h4 := Nat.floor_le (h0 w)
    have h5 := Nat.lt_floor_add_one ((w.val k + 1) * (m : ℝ))
    rw [← h1] at h4 h5
    have h6 : |(w.val k - z.val k) * m| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [h2, h3, h4, h5]
    rw [le_div_iff₀ (pow_pos hm' 2), ← mul_pow, ← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h6
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ => 1 / (m : ℝ)^2) fun k _ => ?_).trans_eq ?_
  · rw [Real.norm_eq_abs, sq_abs]
    exact hk k
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

theorem le_sole (j : Fin N) {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hm : 0 < m) :
    Real.exp (M - M * N / (2 * (m : ℝ)^2)) / (2 * m + 1)^(N : ℕ) ≤ sole j M := by
  let σ := sphereLaw N
  let p (c : Fin N → Fin (2 * m + 1)) : ℝ := σ.real (cell m ⁻¹' {c})
  have hq := measurable_cell (N := N) m
  have hsum : ∑ c, p c = 1 := by
    have h1 : ∑ c, (σ.map (cell m)).real {c} = 1 := by
      have : IsProbabilityMeasure (σ.map (cell m)) :=
        (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
      have h2 := integral_fintype (μ := σ.map (cell m)) (f := fun _ => (1 : ℝ)) .of_finite
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
      exact h2.symm
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ =>
      (map_measureReal_apply hq (measurableSet_singleton c)).symm
  have hsq : 1 / (2 * m + 1 : ℝ)^(N : ℕ) ≤ ∑ c, p c^2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) p
    simp only [one_mul, hsum, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_fun, Fintype.card_fin] at h1
    rw [div_le_iff₀ (by positivity), mul_comm]
    push_cast at h1
    exact h1
  let a := Real.exp (M - M * N / (2 * (m : ℝ)^2))
  have hz (z : Spin N) : a * p (cell m z) ≤ sole j M := by
    rw [← integral_direction j M z]
    have h1 : a * p (cell m z) = ∫ w, (cell m ⁻¹' {cell m z}).indicator (fun _ => a) w ∂σ := by
      rw [integral_indicator_const _ (hq (measurableSet_singleton _)), smul_eq_mul, mul_comm]
    rw [h1]
    refine integral_mono ((integrable_const a).indicator (hq (measurableSet_singleton _)))
      (integrable_spin ((continuous_const.inner continuous_subtypeVal).const_mul M).rexp)
      fun w => ?_
    by_cases hw : cell m w = cell m z
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hw)]
      refine Real.exp_le_exp.mpr ?_
      have h2 := dist_cell hm hw
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hM
      have h4 : M * N / (2 * (m : ℝ)^2) = M * (N / (m : ℝ)^2) / 2 := by
        field_simp
      rw [h4]
      linarith only [h3]
    · rw [Set.indicator_of_notMem hw]
      exact (Real.exp_pos _).le
  have hint : ∫ z, a * p (cell m z) ∂σ = a * ∑ c, p c^2 := by
    rw [integral_const_mul]
    congr 1
    have h1 := integral_map (μ := σ) hq.aemeasurable (f := p)
      (measurable_of_countable p).aestronglyMeasurable
    have : IsProbabilityMeasure (σ.map (cell m)) :=
      (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).mpr inferInstance
    rw [← h1, integral_fintype .of_finite]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_measureReal_apply hq (measurableSet_singleton c), smul_eq_mul, sq]
  have hfin := integral_mono (μ := σ) (f := fun z => a * p (cell m z)) (g := fun _ => sole j M)
    (Integrable.of_bound ((measurable_of_countable p).comp hq |>.const_mul a).aestronglyMeasurable
      (sole j M) (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
        exact hz z)) (integrable_const _) hz
  simp only [integral_const, probReal_univ, one_smul] at hfin
  rw [hint] at hfin
  refine le_trans ?_ hfin
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le

/-- The mean distance to the direction of a strong field has a power rate. -/
theorem lock_le_rate (j : Fin N) {M : ℝ} (hM : 1 ≤ M) :
    lock j M ≤ Real.sqrt (12 * N / Real.sqrt M) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let e (z : Spin N) := Real.exp (M * z.val j)
  have he : Continuous e := ((continuous_coord j).const_mul M).rexp
  let Z := sole j M
  have hZ : 0 < Z := sole_pos j M
  let μ := (sphereLaw N).tilted fun z => M * z.val j
  have : IsProbabilityMeasure μ := isProbabilityMeasure_tilted (integrable_spin he)
  have hμ (f : Spin N → ℝ) : ∫ z, f z ∂μ = (∫ z, f z * e z ∂sphereLaw N) / Z := by
    rw [integral_tilted, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change Real.exp (M * z.val j) / Z * f z = f z * Real.exp (M * z.val j) / Z
    ring
  have hi {f : Spin N → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hd (z : Spin N) : deviation j z^2 = 2 * (1 - z.val j) := by
    rw [deviation, norm_sub_sq_real, norm_eq_of_mem_sphere, norm_pole, real_inner_comm,
      inner_pole]
    ring
  -- Jensen for the inverse weight
  have hj : Real.log Z ≤ M * ∫ z, z.val j ∂μ := by
    have h1 := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (μ := μ) (f := fun z : Spin N => -(M * z.val j)) (Eventually.of_forall fun _ => Set.mem_univ _)
      (hi ((continuous_coord j).const_mul M).neg)
      (hi (((continuous_coord j).const_mul M).neg.rexp))
    have h2 : ∫ z, Real.exp (-(M * z.val j)) ∂μ = Z⁻¹ := by
      rw [hμ]
      have h3 (z : Spin N) : Real.exp (-(M * z.val j)) * e z = 1 := by
        unfold e
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      simp only [h3, integral_const, probReal_univ, one_smul, one_div]
    rw [h2, integral_neg, integral_const_mul, ← Real.le_log_iff_exp_le (inv_pos.mpr hZ),
      Real.log_inv] at h1
    linarith only [h1]
  let m := ⌈Real.sqrt M⌉₊
  have hs1 : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr hM
  have hs0 : 0 < Real.sqrt M := zero_lt_one.trans_le hs1
  have hm : 0 < m := Nat.ceil_pos.mpr hs0
  have hm1 : Real.sqrt M ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ Real.sqrt M + 1 := (Nat.ceil_lt_add_one hs0.le).le
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  have hlog : M - (N : ℕ) / 2 - (N : ℕ) * (5 * Real.sqrt M) ≤ Real.log Z := by
    have h1 := Real.log_le_log (by positivity) (le_sole j hM0.le hm)
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h1
    have h2 : M * (N : ℕ) / (2 * (m : ℝ)^2) ≤ (N : ℕ) / 2 := by
      have h3 : M ≤ (m : ℝ)^2 := by
        have h4 := pow_le_pow_left₀ hs0.le hm1 2
        rwa [Real.sq_sqrt hM0.le] at h4
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith only [mul_le_mul_of_nonneg_right h3 hN.le]
    have h5 : Real.log (2 * m + 1) ≤ 5 * Real.sqrt M := by
      refine (Real.log_le_self (by positivity)).trans ?_
      linarith only [hm2, hs1]
    have h6 := mul_le_mul_of_nonneg_left h5 hN.le
    linarith only [h1, h2, h6]
  have hdev : ∫ z, deviation j z^2 ∂μ ≤ 12 * (N : ℕ) / Real.sqrt M := by
    simp only [hd]
    rw [integral_const_mul, integral_sub (integrable_const _) (hi (continuous_coord j)),
      integral_const, probReal_univ, one_smul]
    have h1 : M * (1 - ∫ z, z.val j ∂μ) ≤ (N : ℕ) / 2 + (N : ℕ) * (5 * Real.sqrt M) := by
      linarith only [hj, hlog]
    rw [le_div_iff₀ hs0]
    refine le_of_mul_le_mul_right ?_ hs0
    have h2 : 2 * (1 - ∫ z, z.val j ∂μ) * Real.sqrt M * Real.sqrt M =
        2 * (M * (1 - ∫ z, z.val j ∂μ)) := by
      rw [mul_assoc, Real.mul_self_sqrt hM0.le]
      ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left hs1 hN.le
    linarith only [h1, h3]
  have hl : lock j M = ∫ z, deviation j z ∂μ := by
    rw [hμ]
    rfl
  rw [hl]
  refine Real.le_sqrt_of_sq_le ((le_of_eq_of_le ?_ (sq_integral_mul_le (ρ := μ)
    (continuous_deviation j) (continuous_const (y := (1 : ℝ))))).trans ?_)
  · simp only [mul_one]
  · simp only [one_pow, integral_const, probReal_univ, one_smul, mul_one]
    exact hdev

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
