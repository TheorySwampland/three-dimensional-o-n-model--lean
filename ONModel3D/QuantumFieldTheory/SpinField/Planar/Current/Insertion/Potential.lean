module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Weight

/-! Integrals of one or two inverse powers, uniform in both centers. When the
centers approach each other, the product of the powers is paid by the larger
of the two powers at their distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation MeasureTheory
open Stress.Geometry Stress.Insertion
open scoped ENNReal

variable {a b c d : ℝ} {L : Set (Point 2)}

/-- An inverse power of the Euclidean distance, infinite at the center. -/
def pole (a : ℝ) (z : Point 2) : ℝ≥0∞ := ENNReal.ofReal (radius z) ^ (-a)

theorem measurable_pole (a : ℝ) : Measurable (pole a) := by
  have hr : Measurable (radius : Point 2 → ℝ) := continuous_radius.measurable
  unfold pole
  fun_prop

theorem ofReal_pole {z : Point 2} (hz : z ≠ 0) (a : ℝ) :
    ENNReal.ofReal (radius z ^ (-a)) = pole a z :=
  (ENNReal.ofReal_rpow_of_pos (radius_pos hz)).symm

theorem ofReal_le_pole (ha : 0 < a) (z : Point 2) :
    ENNReal.ofReal (radius z ^ (-a)) ≤ pole a z := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : radius (0 : Point 2) = 0 := by simp [radius]
    rw [pole, h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (neg_neg_of_pos ha)]
    exact le_top
  · exact (ofReal_pole hz a).le

theorem pole_rpow (a q : ℝ) (z : Point 2) : pole a z ^ q = pole (q * a) z := by
  rw [pole, pole, ← ENNReal.rpow_mul]
  congr 1
  ring

theorem pole_mul (ha : 0 < a) (hb : 0 < b) (z : Point 2) :
    pole a z * pole b z = pole (a + b) z := by
  unfold pole
  rcases eq_or_ne (ENNReal.ofReal (radius z)) 0 with h | h
  · rw [h, ENNReal.zero_rpow_of_neg (neg_neg_of_pos ha),
      ENNReal.zero_rpow_of_neg (neg_neg_of_pos hb),
      ENNReal.zero_rpow_of_neg (neg_neg_of_pos (add_pos ha hb)), ENNReal.top_mul_top]
  · rw [neg_add, ENNReal.rpow_add _ _ h ENNReal.ofReal_ne_top]

theorem pole_mono (hb : 0 < b) (hab : b ≤ a) (z : Point 2) : pole b z ≤ 1 + pole a z := by
  unfold pole
  rcases le_total (ENNReal.ofReal (radius z)) 1 with h | h
  · exact (ENNReal.rpow_le_rpow_of_exponent_ge h (neg_le_neg hab)).trans le_add_self
  · exact (ENNReal.rpow_le_one_of_one_le_of_neg h (neg_neg_of_pos hb)).trans le_self_add

/-- Doubling the distance costs a fixed factor. -/
theorem pole_double (hb : 0 < b) {u w : Point 2} (h : radius u ≤ 2 * radius w) :
    pole b w ≤ 2 ^ b * pole b u := by
  have he : ENNReal.ofReal (radius u) ≤ 2 * ENNReal.ofReal (radius w) := by
    refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hm : pole b w = 2 ^ b * (2 * ENNReal.ofReal (radius w)) ^ (-b) := by
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, add_neg_cancel,
      ENNReal.rpow_zero, one_mul]
    rfl
  rw [hm]
  refine mul_le_mul_right ?_ _
  rw [pole, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow he hb.le)

theorem radius_triangle (x y z : Point 2) :
    radius (x - z) ≤ radius (x - y) + radius (y - z) := by
  have he (u : Point 2) : radius u = ‖WithLp.toLp 2 u‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [he, WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem radius_comm (x y : Point 2) : radius (x - y) = radius (y - x) := by
  rw [← radius_neg, neg_sub]

theorem pole_transfer (ha : 0 < a) (hb : 0 < b) (x w z : Point 2) :
    pole a (z - x) * pole b (z - w) ≤
      2 ^ b * pole b (w - x) * pole a (z - x) + 2 ^ a * pole a (w - x) * pole b (z - w) := by
  have ht := radius_triangle w z x
  rw [radius_comm w z] at ht
  rcases le_total (radius (z - x)) (radius (z - w)) with h | h
  · refine le_trans ?_ le_self_add
    rw [mul_comm]
    exact mul_le_mul_left (pole_double hb (by linarith)) _
  · refine le_trans ?_ le_add_self
    exact mul_le_mul_left (pole_double ha (by linarith)) _

/-- The integral of a single pole with a freely chosen length. -/
def cost (a d : ℝ) (L : Set (Point 2)) : ℝ≥0∞ :=
  ENNReal.ofReal (volume.real L * d ^ (-a) + d ^ (3 - a) * radialMass a)

theorem pole_lintegral (ha : 0 < a) (ha' : a < 3) (hL : volume L ≠ ⊤) (hd : 0 < d)
    (w : Point 2) : ∫⁻ z in L, pole a (z - w) ≤ cost a d L := by
  obtain ⟨hi, hb⟩ := radial_integral_le ha ha' hL hd w
  have h₀ : ∀ᵐ z ∂volume.restrict L, 0 ≤ radius (z - w) ^ (-a) :=
    ae_of_all _ fun z => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi h₀]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [Measure.ae_ne volume w] with z hz
  exact (ofReal_pole (sub_ne_zero.mpr hz) a).symm

theorem pole_pair_lintegral (hb : 0 < b) (hab : b ≤ a) (ha' : a < 3)
    (hL : volume L ≠ ⊤) (x w : Point 2) :
    ∫⁻ z in L, pole a (z - x) * pole b (z - w) ≤
      (2 ^ b * cost a 1 L + 2 ^ a * cost b 1 L) * (1 + pole a (w - x)) := by
  have ha := hb.trans_le hab
  have hm (e : ℝ) (u : Point 2) : Measurable fun z => pole e (z - u) :=
    (measurable_pole e).comp (measurable_id.sub_const u)
  calc
    _ ≤ ∫⁻ z in L, 2 ^ b * pole b (w - x) * pole a (z - x) +
        2 ^ a * pole a (w - x) * pole b (z - w) :=
      lintegral_mono fun z => pole_transfer ha hb x w z
    _ = 2 ^ b * pole b (w - x) * (∫⁻ z in L, pole a (z - x)) +
        2 ^ a * pole a (w - x) * ∫⁻ z in L, pole b (z - w) := by
      rw [lintegral_add_left ((hm a x).const_mul _), lintegral_const_mul _ (hm a x),
        lintegral_const_mul _ (hm b w)]
    _ ≤ 2 ^ b * (1 + pole a (w - x)) * cost a 1 L +
        2 ^ a * (1 + pole a (w - x)) * cost b 1 L := by
      gcongr
      · exact pole_mono hb hab _
      · exact pole_lintegral ha ha' hL one_pos x
      · exact le_add_self
      · exact pole_lintegral hb (hab.trans_lt ha') hL one_pos w
    _ = _ := by ring

theorem cost_ne_top (a d : ℝ) (L : Set (Point 2)) : cost a d L ≠ ⊤ := ENNReal.ofReal_ne_top

/-- A marked pole at the center, and unmarked poles at the center and at each
later slot. The constant is common to all centers. -/
theorem marked_row (hc : 0 < c) (hb : 0 < b) (hab : b ≤ a) (hac : a + c < 3)
    (hL : volume L ≠ ⊤) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x : Point 2, RowBound (fun z => 1 + pole c (z - x)) (pole b)
      (fun z => pole a (z - x)) (volume.restrict L) M := by
  have ha := hb.trans_le hab
  have hm (e : ℝ) (u : Point 2) : Measurable fun z => pole e (z - u) :=
    (measurable_pole e).comp (measurable_id.sub_const u)
  let P := volume L + cost c 1 L
  let Q := cost a 1 L + cost (a + c) 1 L
  let R := 2 ^ b * cost a 1 L + 2 ^ a * cost b 1 L
  have h2 (e : ℝ) (he : 0 < e) : (2 : ℝ≥0∞) ^ e ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg he.le ENNReal.ofNat_ne_top
  have hR : R ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (h2 b hb) (cost_ne_top _ _ _),
      ENNReal.mul_ne_top (h2 a ha) (cost_ne_top _ _ _)⟩
  refine ⟨P + (cost b 1 L + (Q + R)), ?_, fun x => ⟨?_, fun w => ?_, ?_, fun w => ?_⟩⟩
  · simp only [P, Q, ne_eq, ENNReal.add_eq_top, hL, cost_ne_top, hR, or_self, not_false_eq_true]
  · refine le_trans ?_ le_self_add
    rw [lintegral_add_left measurable_const, setLIntegral_one]
    exact add_le_add le_rfl (pole_lintegral hc (by linarith) hL one_pos x)
  · exact (pole_lintegral hb (by linarith) hL one_pos w).trans
      (le_self_add.trans le_add_self)
  · refine le_trans ?_ ((le_self_add.trans le_add_self).trans le_add_self)
    simp only [mul_add, mul_one, pole_mul ha hc]
    rw [lintegral_add_left (hm a x)]
    exact add_le_add (pole_lintegral ha (by linarith) hL one_pos x)
      (pole_lintegral (add_pos ha hc) hac hL one_pos x)
  · refine (pole_pair_lintegral hb hab (by linarith) hL x w).trans (mul_le_mul_left ?_ _)
    exact (le_add_self.trans le_add_self).trans le_add_self

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
