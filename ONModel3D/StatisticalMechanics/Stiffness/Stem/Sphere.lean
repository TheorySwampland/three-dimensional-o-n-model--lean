module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Axes
import ONModel3D.StatisticalMechanics.Stiffness.Mark.Gibbs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two orthogonal coordinates of a uniform spin are both small with a
probability of the order of the product of the bounds. Therefore the product of
their inverses has every moment of order below one, continuity/span.md
section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory Set
open Mark (Axes)
open scoped InnerProductSpace ENNReal Pointwise

variable {N : ℕ+}

/-- An orthonormal basis which contains both axes. -/
theorem exists_basis (E : Axes N) : ∃ (b : OrthonormalBasis (Fin N) ℝ (SpinSpace N)) (i j : Fin N),
    i ≠ j ∧ b i = E.p ∧ b j = E.q := by
  have h2 := E.two_le
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let v (k : Fin N) : SpinSpace N := if k = i then E.p else E.q
  have ho : Orthonormal ℝ (({i, j} : Set (Fin N)).domRestrict v) := by
    constructor
    · rintro ⟨k, hk⟩
      change ‖v k‖ = 1
      unfold v
      split
      exacts [E.norm_p, E.norm_q]
    · rintro ⟨k, hk⟩ ⟨l, hl⟩ hkl
      have hn : k ≠ l := fun h => hkl (Subtype.ext h)
      change ⟪v k, v l⟫_ℝ = 0
      rcases hk with rfl | hk <;> rcases hl with rfl | hl
      · exact (hn rfl).elim
      · rw [Set.mem_singleton_iff.mp hl]
        simpa [v, hij.symm] using E.orthogonal
      · rw [Set.mem_singleton_iff.mp hk]
        simpa [v, hij.symm] using E.inner_qp
      · exact (hn (hk.trans hl.symm)).elim
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b, i, j, hij, ?_, ?_⟩
  · rw [hb i (by simp)]
    simp [v]
  · rw [hb j (by simp)]
    simp [v, hij.symm]

/-- Both coordinates of a uniform spin are small. -/
theorem exists_corner (N : ℕ+) : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (E : Axes N) (s t : ℝ), 0 < s → 0 < t →
    sphereLaw N {v | |⟪E.p, v.val⟫_ℝ| < s ∧ |⟪E.q, v.val⟫_ℝ| < t} ≤
      C * (ENNReal.ofReal s * ENNReal.ofReal t) := by
  let S := (volume : Measure (SpinSpace N)).toSphere
  let c : ℝ≥0∞ := (S univ)⁻¹ * (Module.finrank ℝ (SpinSpace N) * 2^(N:ℕ))
  let _ : Nonempty (Fin (N : ℕ)) := ⟨⟨0, N.pos⟩⟩
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (mt Measure.measure_univ_eq_zero.mp
    (Measure.toSphere_ne_zero _))) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
  refine ⟨c, hc, fun E s t hs ht => ?_⟩
  obtain ⟨b, i, j, hij, hi, hj⟩ := exists_basis E
  let A : Set (Spin N) := {v | |⟪E.p, v.val⟫_ℝ| < s ∧ |⟪E.q, v.val⟫_ℝ| < t}
  have hc (p : SpinSpace N) : Continuous fun v : Spin N => |⟪p, v.val⟫_ℝ| :=
    (continuous_const.inner continuous_subtypeVal).abs
  have hm : MeasurableSet A :=
    ((isOpen_lt (hc E.p) continuous_const).inter (isOpen_lt (hc E.q) continuous_const)).measurableSet
  let W (k : Fin N) : Set ℝ :=
    if k = i then Ioo (-s) s else if k = j then Ioo (-t) t else Icc (-1) 1
  have hsub : Ioo (0:ℝ) 1 • ((↑) '' A) ⊆
      b.repr ⁻¹' (WithLp.ofLp ⁻¹' (Set.univ.pi W) : Set (SpinSpace N)) := by
    rintro _ ⟨r, hr, _, ⟨v, hv, rfl⟩, rfl⟩ k _
    have h1 : |b.repr (r • v.val) k| ≤ |⟪b k, v.val⟫_ℝ| := by
      rw [b.repr_apply_apply, real_inner_smul_right, abs_mul, abs_of_pos hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2.le
    change b.repr (r • v.val) k ∈ W k
    by_cases hki : k = i
    · subst hki
      simp only [W, ite_true]
      rw [hi] at h1
      exact abs_lt.mp (h1.trans_lt hv.1)
    · by_cases hkj : k = j
      · subst hkj
        simp only [W, ite_eq_right hki, ite_true]
        rw [hj] at h1
        exact abs_lt.mp (h1.trans_lt hv.2)
      · simp only [W, ite_eq_right hki, ite_eq_right hkj]
        refine abs_le.mp (h1.trans ((abs_real_inner_le_norm _ _).trans_eq ?_))
        rw [b.norm_eq_one, norm_eq_of_mem_sphere, one_mul]
  have hW : MeasurableSet (Set.univ.pi W) := MeasurableSet.univ_pi fun k => by
    simp only [W]
    split_ifs
    exacts [measurableSet_Ioo, measurableSet_Ioo, measurableSet_Icc]
  have hvol : volume (b.repr ⁻¹' (WithLp.ofLp ⁻¹' (Set.univ.pi W) : Set (SpinSpace N))) ≤
      2^(N:ℕ) * (ENNReal.ofReal s * ENNReal.ofReal t) := by
    rw [b.measurePreserving_repr.measure_preimage
      ((PiLp.volume_preserving_ofLp (Fin N)).measurable hW).nullMeasurableSet,
      (PiLp.volume_preserving_ofLp (Fin N)).measure_preimage hW.nullMeasurableSet, volume_pi_pi]
    have h2 (k : Fin N) : volume (W k) ≤
        2 * ((if k = i then ENNReal.ofReal s else 1) * if k = j then ENNReal.ofReal t else 1) := by
      have h3 (u : ℝ) : volume (Ioo (-u) u) = 2 * ENNReal.ofReal u := by
        rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat]
      simp only [W]
      split_ifs with h4 h5
      · exact (hij (h4.symm.trans h5)).elim
      · rw [h3, mul_one]
      · rw [h3, one_mul]
      · rw [Real.volume_Icc]
        norm_num
    refine (Finset.prod_le_prod fun k _ => h2 k).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i, Finset.prod_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  rw [sphereLaw, smul_apply, smul_eq_mul, Measure.toSphere_apply' _ hm]
  refine (mul_le_mul_right (mul_le_mul_right ((measure_mono hsub).trans hvol) _) _).trans_eq ?_
  simp only [c, S, mul_assoc]

/-- A coordinate cost is bounded by a dyadic sum. -/
theorem exp_log_le {θ : ℝ} (hθ : 0 ≤ θ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ENNReal.ofReal (Real.exp (θ * -Real.log t)) ≤
      ∑' m : ℕ, ENNReal.ofReal (2 ^ (θ * (m + 1))) * {s | s < 2 * (1/2:ℝ) ^ m}.indicator 1 t := by
  rcases ht.1.eq_or_lt with rfl | h0
  · refine le_trans ?_ (le_tsum _ 0)
    rw [Set.indicator_of_mem (by simp), Pi.one_apply, mul_one, Real.log_zero, neg_zero, mul_zero,
      Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
  · obtain ⟨m, h1, h2⟩ := exists_nat_pow_near_of_lt_one h0 ht.2 (by norm_num : (0:ℝ) < 1/2)
      (by norm_num)
    refine le_trans ?_ (le_tsum _ m)
    rw [Set.indicator_of_mem (show t < 2 * (1/2:ℝ) ^ m by
      have : (0:ℝ) < (1/2) ^ m := by positivity
      linarith only [h2, this]), Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos two_pos, ← mul_assoc, mul_comm (Real.log 2), mul_assoc]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ)
    have h3 := Real.log_le_log (by positivity) h1.le
    rw [Real.log_pow, one_div, Real.log_inv] at h3
    push_cast at h3
    linarith only [h3]

private theorem sum_ne_top {θ : ℝ} (hθ : θ < 1) :
    ∑' m : ℕ, ENNReal.ofReal (2 ^ (θ * (m + 1))) * ENNReal.ofReal (2 * (1/2:ℝ) ^ m) ≠ ∞ := by
  have he (m : ℕ) : ENNReal.ofReal (2 ^ (θ * (m + 1))) * ENNReal.ofReal (2 * (1/2:ℝ) ^ m) =
      ENNReal.ofReal (2 ^ (θ + 1) * (2 ^ (θ - 1)) ^ m) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (2 ^ (θ - 1)) m, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos, one_div, ← Real.rpow_natCast, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two]
    nth_rewrite 2 [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  simp only [he]
  have hs : Summable fun m : ℕ => (2:ℝ) ^ (θ + 1) * (2 ^ (θ - 1)) ^ m :=
    (summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hθ))).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-- Inverse moments of the product of two orthogonal coordinates. -/
theorem exists_price (N : ℕ+) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : ∃ K : ℝ, 1 ≤ K ∧ ∀ E : Axes N,
    ∫⁻ v, ENNReal.ofReal (Real.exp (θ * (-Real.log |⟪E.p, v.val⟫_ℝ| +
      -Real.log |⟪E.q, v.val⟫_ℝ|))) ∂sphereLaw N ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, h⟩ := exists_corner N
  let w (m : ℕ) := ENNReal.ofReal (2 ^ (θ * (m + 1)))
  let s (m : ℕ) : ℝ := 2 * (1/2) ^ m
  let T := ∑' m : ℕ, w m * ENNReal.ofReal (s m)
  have hT : T ≠ ∞ := sum_ne_top h1
  have hK : C * (T * T) ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.mul_ne_top hT hT)
  refine ⟨max 1 (C * (T * T)).toReal, le_max_left _ _, fun E => ?_⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ENNReal.ofReal_toReal hK]
  have hc (p : SpinSpace N) : Continuous fun v : Spin N => |⟪p, v.val⟫_ℝ| :=
    (continuous_const.inner continuous_subtypeVal).abs
  let A (m n : ℕ) : Set (Spin N) := {v | |⟪E.p, v.val⟫_ℝ| < s m ∧ |⟪E.q, v.val⟫_ℝ| < s n}
  have hA (m n) : MeasurableSet (A m n) := ((isOpen_lt (hc E.p) continuous_const).inter
    (isOpen_lt (hc E.q) continuous_const)).measurableSet
  have hu (p : SpinSpace N) (hp : ‖p‖ = 1) (v : Spin N) : |⟪p, v.val⟫_ℝ| ∈ Icc (0:ℝ) 1 := by
    refine ⟨abs_nonneg _, (abs_real_inner_le_norm _ _).trans_eq ?_⟩
    rw [hp, norm_eq_of_mem_sphere, one_mul]
  have hle (v : Spin N) : ENNReal.ofReal (Real.exp (θ * (-Real.log |⟪E.p, v.val⟫_ℝ| +
      -Real.log |⟪E.q, v.val⟫_ℝ|))) ≤ ∑' m, ∑' n, w m * w n * (A m n).indicator 1 v := by
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (mul_le_mul' (exp_log_le h0 (hu _ E.norm_p v)) (exp_log_le h0 (hu _ E.norm_q v))).trans
      (le_of_eq ?_)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [indicator_apply, indicator_apply, indicator_apply]
    change w m * (if |⟪E.p, v.val⟫_ℝ| < s m then 1 else 0) *
      (w n * if |⟪E.q, v.val⟫_ℝ| < s n then 1 else 0) =
        w m * w n * if |⟪E.p, v.val⟫_ℝ| < s m ∧ |⟪E.q, v.val⟫_ℝ| < s n then 1 else 0
    by_cases h1 : |⟪E.p, v.val⟫_ℝ| < s m <;> by_cases h2 : |⟪E.q, v.val⟫_ℝ| < s n <;>
      simp only [h1, h2, ite_true, ite_false, and_true, and_false, mul_one, mul_zero, zero_mul]
  calc _ ≤ ∫⁻ v, ∑' m, ∑' n, w m * w n * (A m n).indicator 1 v ∂sphereLaw N := lintegral_mono hle
    _ = ∑' m, ∑' n, w m * w n * sphereLaw N (A m n) := by
        have hi (m n) : Measurable fun v => w m * w n * (A m n).indicator (1 : Spin N → ℝ≥0∞) v :=
          (measurable_one.indicator (hA m n)).const_mul _
        rw [lintegral_tsum fun m => (Measurable.tsum (hi m)).aemeasurable]
        refine tsum_congr fun m => ?_
        rw [lintegral_tsum fun n => (hi m n).aemeasurable]
        refine tsum_congr fun n => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hA m n)), lintegral_indicator_one (hA m n)]
    _ ≤ ∑' m, ∑' n, C * ((w m * ENNReal.ofReal (s m)) * (w n * ENNReal.ofReal (s n))) := by
        refine tsum_le_tsum fun m => tsum_le_tsum fun n => ?_
        refine (mul_le_mul_right (h E (s m) (s n) (by positivity) (by positivity)) _).trans_eq ?_
        ring
    _ = C * (T * T) := by
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, T]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
