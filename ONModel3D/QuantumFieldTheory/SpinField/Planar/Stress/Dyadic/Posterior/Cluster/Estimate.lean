module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean

/-! A common bound for two means and their total variation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

/-- The radius scales with the degree of the moment, while the
comparison parameter is shared by every factor in a product. -/
structure Pair (x y K d : ℝ) : Prop where
  left : |x| ≤ K
  right : |y| ≤ K
  gap : |x - y| ≤ K * d

variable {x y z w K L d : ℝ}

theorem Pair.nonneg (h : Pair x y K d) : 0 ≤ K := (abs_nonneg _).trans h.left

theorem Pair.const (hd : 0 ≤ d) (hx : 0 ≤ x) : Pair x x x d := by
  exact ⟨le_of_eq (abs_of_nonneg hx), le_of_eq (abs_of_nonneg hx), by
    rw [sub_self, abs_zero]; positivity⟩

theorem Pair.add (h : Pair x y K d) (g : Pair z w L d) : Pair (x + z) (y + w) (K + L) d := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left g.left),
    (abs_add_le _ _).trans (add_le_add h.right g.right), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.gap g.gap)

theorem Pair.sub (h : Pair x y K d) (g : Pair z w L d) : Pair (x - z) (y - w) (K + L) d := by
  refine ⟨(abs_sub _ _).trans (add_le_add h.left g.left),
    (abs_sub _ _).trans (add_le_add h.right g.right), ?_⟩
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add h.gap g.gap)

theorem Pair.mul (h : Pair x y K d) (g : Pair z w L d) : Pair (x * z) (y * w) (2 * K * L) d := by
  have hu : K * L ≤ 2 * K * L := by
    rw [two_mul, add_mul]
    exact le_add_of_nonneg_left (mul_nonneg h.nonneg g.nonneg)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left g.left (abs_nonneg _) h.nonneg).trans hu
  · rw [abs_mul]
    exact (mul_le_mul h.right g.right (abs_nonneg _) h.nonneg).trans hu
  rw [show x * z - y * w = (x - y) * z + y * (z - w) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul h.gap g.left (abs_nonneg _) ((abs_nonneg _).trans h.gap))
    (mul_le_mul h.right g.gap (abs_nonneg _) h.nonneg)).trans_eq (by ring)

variable {E : Type} [MeasurableSpace E] {P Q : Measure E} {F : E → ℝ} {r R : ℝ}

/-- A second moment under a local posterior law. -/
structure Square (P : Measure E) (F : E → ℝ) (A : ℝ) : Prop where
  measurable : Measurable F
  integrable : Integrable (fun x => F x ^ 2) P
  le : (∫ x, F x ^ 2 ∂P) ≤ A

theorem Square.mono (h : Square P F K) (hk : K ≤ L) : Square P F L :=
  ⟨h.measurable, h.integrable, h.le.trans hk⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Square.mean_integrable (h : Square P F K) : Integrable F P :=
  ((memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).mpr h.integrable).integrable
    (by norm_num)

theorem Square.error (h : Square P F K) (hr : 0 < r) :
    |(∫ x, F x ∂P) - ∫ x, Trim.clip r (F x) ∂P| ≤ K / r := by
  have hi : Integrable (fun x => Trim.clip r (F x)) P :=
    ((clip_test hr.le).comp h.measurable).integrable P
  rw [← integral_sub h.mean_integrable hi]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono (h.mean_integrable.sub hi).abs (h.integrable.div_const r)
      (fun x => clip_error_sq hr (F x))).trans ?_)
  rw [integral_div]
  exact div_le_div_of_nonneg_right h.le hr.le

theorem Square.abs_mean (h : Square P F (K * R ^ 2)) (hk : 0 ≤ K) (hR : 0 < R) :
    |∫ x, F x ∂P| ≤ (1 + 2 * K) * R := by
  have ha : |∫ x, Trim.clip R (F x) ∂P| ≤ R :=
    ((clip_test hR.le).comp h.measurable).mean P
  have hb := h.error hR
  rw [show K * R ^ 2 / R = K * R by field_simp] at hb
  have ht := abs_sub_le (∫ x, F x ∂P) (∫ x, Trim.clip R (F x) ∂P) 0
  simp only [sub_zero] at ht
  linarith only [ha, hb, ht, mul_nonneg hk hR.le]

theorem Square.pair (hp : Square P F (K * R ^ 2)) (hq : Square Q F (K * R ^ 2))
    (hk : 0 ≤ K) (hR : 0 < R) :
    Pair (∫ x, F x ∂P) (∫ x, F x ∂Q) ((1 + 2 * K) * R) (Real.sqrt (tvDist P Q)) := by
  refine ⟨hp.abs_mean hk hR, hq.abs_mean hk hR, ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ tvDist P Q from tvDist_nonneg) with h | h
  · rw [tvDist_eq_zero_iff.mp h.symm, sub_self, abs_zero]
    positivity
  let t := Real.sqrt (tvDist P Q)
  have ht : 0 < t := Real.sqrt_pos.mpr h
  let r := R / t
  have hr : 0 < r := div_pos hR ht
  let G := fun x => Trim.clip r (F x)
  have hg : |(∫ x, G x ∂P) - (∫ x, G x ∂Q)| ≤ r * tvDist P Q :=
    ((clip_test hr.le).comp hp.measurable).variation
  refine (abs_sub_le _ (∫ x, G x ∂P) _).trans
    ((add_le_add (hp.error hr) ((abs_sub_le _ (∫ x, G x ∂Q) _).trans
      (add_le_add hg ((abs_sub_comm _ _).trans_le (hq.error hr))))).trans_eq ?_)
  change K * R ^ 2 / r + (r * tvDist P Q + K * R ^ 2 / r) = (1 + 2 * K) * R * t
  rw [← show t ^ 2 = tvDist P Q from Real.sq_sqrt h.le]
  dsimp only [r]
  field_simp
  ring

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
