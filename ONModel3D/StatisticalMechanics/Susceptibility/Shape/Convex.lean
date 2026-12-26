module

public import ONModel3D.StatisticalMechanics.Susceptibility.Section.Result

/-! Parity and logarithmic convexity of the transfer level pass to the
pressure gain after the width limit. A bounded homogeneous field may
be kept in both the numerator and the reference level. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape

open Filter Pressure
open FixedCenter.Large.Charge
open Stiffness.Slab (Plate fieldPotential)

variable {N : ℕ+} {i j : Fin N} {β B : ℝ}

theorem section_even (β : ℝ) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] :
    sectionLog β hij h (-t) M = sectionLog β hij h t M := by
  unfold sectionLog
  rw [level_neg β _ (fun _ => t)]

theorem section_convex (hβ : 0 ≤ β) (hij : i ≠ j) (h x y : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (M : ℕ) [NeZero M] :
    sectionLog β hij h (a * x + b * y) M ≤
      a * sectionLog β hij h x M + b * sectionLog β hij h y M := by
  let T := fun _ : Plate M => (plane hij).turn
  let V := fieldPotential β i h M
  have hc := level_convex hβ T (fun _ => x) (fun _ => y - x) V 0 hb (by linarith)
  have he : x + b * (y - x) = a * x + b * y := by rw [show a = 1 - b by linarith]; ring
  simp only [smul_zero, add_zero, he, show x + (y - x) = y by ring,
    show 1 - b = a by linarith] at hc
  have hx := level_pos hβ T (fun _ => x) V
  have hy := level_pos hβ T (fun _ => y) V
  have hl := Real.log_le_log (level_pos hβ _ _ _) hc
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx, Real.log_rpow hy] at hl
  unfold sectionLog
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right hl (sq_nonneg _)

theorem bulk_convex (hβ : 0 ≤ β) (hij : i ≠ j) (h : ℝ) :
    ConvexOn ℝ Set.univ (bulk β hij h) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto' (Section.tendsto hβ hij h _)
    (((Section.tendsto hβ hij h x).const_mul a).add ((Section.tendsto hβ hij h y).const_mul b))
    (fun m => section_convex hβ hij h x y ha hb hab (m + 1))

theorem section_gain (hβ : 0 ≤ β) (hij : i ≠ j) (h t : ℝ) (M : ℕ) [NeZero M] :
    sectionLog β hij h t M - sectionLog β hij h 0 M ∈
      Set.Icc 0 (β * (Real.cosh t - 1)) := by
  let T := fun _ : Plate M => (plane hij).turn
  let V := fieldPotential β i h M
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have ht := level_pos hβ T (fun _ => t) V
  have hz := level_zero_pos β T V
  unfold sectionLog
  rw [← sub_div]
  refine ⟨div_nonneg (sub_nonneg.mpr (Real.log_le_log hz (level_zero_le hβ _ _ _)))
    (by positivity), ?_⟩
  have hu := Real.log_le_log ht (level_le_exp hβ _ _ _)
  rw [Real.log_mul (Real.exp_ne_zero _) hz.ne', Real.log_exp, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  have hcard : (Fintype.card (Plate M) : ℝ) = (M : ℝ) ^ 2 := by simp [Plate, sq]
  rw [hcard] at hu
  rw [div_le_iff₀ (by positivity)]
  exact (sub_le_iff_le_add.mpr hu).trans_eq (by ring)

theorem gain_shape (hβ : 0 ≤ β) (hB : β ≤ B) (hij : i ≠ j) (h : ℝ) :
    Pressure.Shape B (gain β hij h) := by
  refine ⟨sub_self _, ?_, ?_, ?_, ?_⟩
  · intro t
    refine tendsto_nhds_unique (Section.tendsto_gain hβ hij h (-t))
      ((Section.tendsto_gain hβ hij h t).congr fun m => ?_)
    rw [section_even]
  · exact (bulk_convex hβ hij h).sub (concaveOn_const (bulk β hij h 0) convex_univ)
  · intro t ht
    have hc := cosh_sub_one_le (abs_nonneg t) ht
    rw [Real.cosh_abs, sq_abs] at hc
    refine (le_of_tendsto' (Section.tendsto_gain hβ hij h t)
      (fun m => (section_gain hβ hij h t (m + 1)).2)).trans ?_
    exact (mul_le_mul_of_nonneg_left hc hβ).trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  · exact fun t => ge_of_tendsto' (Section.tendsto_gain hβ hij h t)
      (fun m => (section_gain hβ hij h t (m + 1)).1)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Shape
