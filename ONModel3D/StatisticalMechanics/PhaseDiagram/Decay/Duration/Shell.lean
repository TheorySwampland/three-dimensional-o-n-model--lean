module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Rate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The bounds of `Frame` for a boundary state with `R * g R → a > 0`,
summable/duration.md. The inner shell lies between two fixed multiples of the scale
and the translations fill a box of the same scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical (susceptibility slidingConstant)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Growth (charge_nonneg charge_one table_pair table_double charge_le_axis axial_pos axial_anti
  double_sq double_pos double_anti radius_cast radius_neg radius_add)
open Threshold (BoundaryState)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Tables of nonnegative windows are nonnegative, by the passage from the tori. -/
theorem positive (h : BoundaryState β ν) (hij : i ≠ j) : Positive i j ν := by
  intro P M hP hM
  refine ge_of_tendsto (tendsto_table (i := i) (j := j) h P M) (Eventually.of_forall fun k => ?_)
  refine Product.table_nonneg hij (fun _ => h.pos.le) (fun f hf => ?_) fun f hf => ?_
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hP w hw)
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hM w hw)

theorem two_unit (h : BoundaryState β ν) (x y : Site) :
    two i j ν (unit x) (unit y) = charge i j 1 ν (y - x) := by
  rw [← table_pair h.stationary, ← windowed_unit]
  simp [two]

theorem double_le_axial (h : BoundaryState β ν) (hij : i ≠ j) (hb : RowBound i j ν) (R : ℕ) :
    double i j ν R ≤ √2 * axial i j ν R := by
  have ha := (axial_pos h hij R).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [double_sq h hij, mul_pow, Real.sq_sqrt zero_le_two]
  have hr := hb (unit 0) {unit (axis R), unit (axis R)} (unit_nonneg 0) (by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
    rintro w rfl
    exact unit_nonneg _)
  have ht := table_double (i := i) (j := j) h.stationary 0 (axis R)
  rw [sub_zero, ← windowed_unit] at ht
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at ht
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    two_unit h, sub_zero, Multiset.replicate_succ, Multiset.replicate_zero,
    Multiset.cons_zero, ht] at hr
  refine hr.trans_eq ?_
  norm_num [Nat.factorial, axial]
  ring

/-- The window of a box. -/
def full (Q : Finset Site) : Window := ∑ x ∈ Q, unit x

theorem window_full (Q : Finset Site) (σ : SpinConfiguration N) :
    window i j (full Q) σ = ∑ x ∈ Q, coord i j (σ x) := by
  classical
  unfold full
  induction Q using Finset.induction_on with
  | empty => simp [window]
  | insert x Q hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, window_add, ih, window_unit]

theorem full_nonneg (Q : Finset Site) : 0 ≤ full Q := Finset.sum_nonneg fun x _ => unit_nonneg x

theorem two_full (h : BoundaryState β ν) (Q : Finset Site) :
    two i j ν (full Q) (full Q) = ∑ x ∈ Q, ∑ y ∈ Q, charge i j 1 ν (y - x) := by
  have he (σ : SpinConfiguration N) : spread i j {full Q} {full Q} σ =
      ∑ x ∈ Q, ∑ y ∈ Q, spread i j {unit x} {unit y} σ := by
    simp only [spread, Multiset.map_singleton, Multiset.prod_singleton, window_full, window_unit,
      map_sum, Finset.sum_mul_sum]
  rw [two, windowed]
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => integrable_spread _ _,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => integrable_spread _ _, Complex.re_sum]
  exact Finset.sum_congr rfl fun y _ => two_unit h x y

/-- The variance of a box is at most of order `L ^ 5`. -/
theorem two_box_le (h : BoundaryState β ν) (hij : i ≠ j) {L : ℕ} (hL : 1 ≤ L) :
    two i j ν (full (box L)) (full (box L)) ≤
      216 * slidingConstant * susceptibility ν 1 * L ^ 5 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hN : 2 / (N : ℝ) ≤ 2 := div_le_self zero_le_two (by exact_mod_cast Nat.succ_le_of_lt N.pos)
  have hrow (x) (hx : x ∈ box L) : ∑ y ∈ box L, charge i j 1 ν (y - x) ≤
      2 * susceptibility ν (2 * L) := by
    have hs : ∑ y ∈ box L, charge i j 1 ν (y - x) ≤ ∑ z ∈ box (2 * L), charge i j 1 ν z := by
      rw [← Finset.sum_image (s := box L) (g := fun y => y - x) (f := fun z => charge i j 1 ν z)
        fun _ _ _ _ he => sub_left_injective he]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ =>
        charge_nonneg h hij 1 z
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      rw [← radius_le] at hx hy ⊢
      have := radius_add y (-x)
      rw [radius_neg, ← sub_eq_add_neg] at this
      omega
    refine hs.trans ?_
    simp only [charge_one h.stationary h.isotropic]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right hN (Finset.sum_nonneg fun z _ => (h.point z).1)
  have hsc := h.scale 1 (2 * L) one_pos (by omega)
  rw [div_le_iff₀ (by positivity)] at hsc
  have hcard : ((box L).card : ℝ) ≤ 27 * L ^ 3 := by
    simpa using (Stiffness.Compact.box_card_le 1 hL).trans_eq (by norm_num)
  have hsus : 0 ≤ susceptibility ν (2 * L) := Finset.sum_nonneg fun z _ => (h.point z).1
  rw [two_full h]
  calc
    _ ≤ ((box L).card : ℝ) * (2 * susceptibility ν (2 * L)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hrow
    _ ≤ 27 * L ^ 3 * (2 * (slidingConstant * (susceptibility ν 1 / ((1 : ℕ) : ℝ) ^ 2) *
        ((2 * L : ℕ) : ℝ) ^ 2)) := by gcongr
    _ = _ := by push_cast; ring

/-- All moments of a box in the single charge. -/
theorem single_moment (h : BoundaryState β ν) (hij : i ≠ j) (hb : RowBound i j ν) {L l : ℕ}
    (hL : 1 ≤ L) :
    ∫ σ, ‖∑ x ∈ box L, coord i j (σ x)‖ ^ (2 * l) ∂ν.toMeasure ≤
      l.factorial * (216 * slidingConstant * susceptibility ν 1 * L ^ 5) ^ l := by
  have hr := hb (full (box L)) (Multiset.replicate l (full (box L))) (full_nonneg _)
    fun w hw => (Multiset.eq_of_mem_replicate hw) ▸ full_nonneg _
  rw [Multiset.card_replicate, Multiset.map_replicate, Multiset.prod_replicate] at hr
  have he : windowed i j ν (Multiset.replicate l (full (box L)))
      (Multiset.replicate l (full (box L))) =
      ∫ σ, ‖∑ x ∈ box L, coord i j (σ x)‖ ^ (2 * l) ∂ν.toMeasure := by
    rw [windowed_re]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [spread, Multiset.map_replicate, Multiset.prod_replicate, window_full]
    rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
      Complex.ofReal_re, ← pow_mul]
  rw [← he]
  refine hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (two_box_le h hij hL) l)
    (Nat.cast_nonneg _))
  exact positive h hij _ _ (by simpa using full_nonneg _) (by simpa using full_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
