module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingGuess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two steps which see the estimator of a visit, moderate.md, section 四, paragraph 配对. The
mean of the square is paid by the mass term, the rest of a successful reading by the
one-site bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

namespace Visit

variable {I C : Type} {n m : ℕ} {V : Visit I C n m} [Fintype I] [DecidableEq I] [DecidableEq C]
  {D : Data I C} {K : ℝ}

namespace Valid

variable {ω : Fin n → Bool} {i : Fin n} {w w' w'' : Table I C → ℝ}

omit [DecidableEq I] [DecidableEq C] in
/-- Young's inequality for the mass term. -/
theorem young {h : ℝ} (hh : 0 < h) (c w : ℝ) : 2 * c * w ≤ 4 / h * c ^ 2 + h / 4 * w ^ 2 := by
  have e : 4 / h * c ^ 2 + h / 4 * w ^ 2 - 2 * c * w = (4 * c - h * w) ^ 2 / (4 * h) := by
    field_simp
    ring
  linarith [show 0 ≤ (4 * c - h * w) ^ 2 / (4 * h) by positivity]

theorem cost_split (hD : D.Valid) (hV : V.Valid D K) (hw : Tame w) (hw' : Tame w') :
    ∫ z, D.cost (V.site i, V.axes 0) w w' z ∂D.law =
      ∫ z, D.two (V.site i) (V.site i) z * w' z ^ 2 ∂D.law +
        V.h * ∫ z, D.mag (V.site i) z * w z ^ 2 ∂D.law := by
  have h1 : Tame fun z => D.two (V.site i) (V.site i) z * w' z ^ 2 := by tame_table
  have h2 : Tame fun z => D.mag (V.site i) z * w z ^ 2 := by tame_table
  rw [← integral_const_mul, ← integral_add (h1.integrable hD) ((h2.const_mul V.h).integrable hD)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Data.cost, hV.field_site]
  ring

/-- The successful reading. -/
theorem first_le (hD : D.Valid) (hV : V.Valid D K) (hi : ω i = true)
    (hw : Smooth (V.site i, V.axes 0) w w') (hw' : Smooth (V.site i, V.axes 0) w' w'')
    (h0 : ∀ z, z ∉ V.pick ω i → w z = 0 ∧ w' z = 0)
    (hk : ∀ z z', (∀ v ∈ V.read i ω z, ∀ k, z (v, k) = z' (v, k)) →
      V.height i z = V.height i z' → w z = w z' ∧ w' z = w' z') :
    ∫ z, D.mag (V.site i) z * w z * V.slope ω i z ∂D.law ≤
      16 * K / V.p ^ 2 * ∫ z, V.share ω i z ^ 2 ∂D.law +
        4 / V.h * ∫ z, V.d i ω z ^ 2 * V.share ω i z ∂D.law +
          1 / 4 * ∫ z, D.cost (V.site i, V.axes 0) w w' z ∂D.law := by
  have hp := hV.p_pos
  have hh := hV.h_pos
  have tw := hw.tame
  have tw' := hw.tame'
  have ts := hV.tame_share ω i
  have td := hV.tame_d ω i
  have tx := hV.tame_x ω i
  have tY := tame_height (V := V) i
  have t1 : Tame fun z => D.mag (V.site i) z * (2 * (V.d i ω z * V.share ω i z) * w z) := by
    tame_table
  have t2 : Tame fun z => D.mag (V.site i) z *
      (V.height i z - V.d i ω z * V.share ω i z) * w z := by tame_table
  have t3 : Tame fun z => (V.d i ω z * V.share ω i z) ^ 2 * D.mag (V.site i) z := by tame_table
  have t4 : Tame fun z => D.mag (V.site i) z * w z ^ 2 := by tame_table
  have t5 : Tame fun z => D.two (V.site i) (V.site i) z * w' z ^ 2 := by tame_table
  have t6 : Tame fun z => V.share ω i z ^ 2 := by tame_table
  have hs (z) (hz : z ∈ V.pick ω i) :
      0 < V.x i ω z ∧ V.share ω i z = (V.x i ω z)⁻¹ := by
    rcases hV.share_cases ω i z with h | h
    exacts [h.2, absurd hz.1 h.1]
  have e1 : ∫ z, D.mag (V.site i) z * w z * V.slope ω i z ∂D.law =
      ∫ z, D.mag (V.site i) z * (2 * (V.d i ω z * V.share ω i z) * w z) ∂D.law +
        2 / V.p * ∫ z, (V.pick ω i).indicator (fun z => D.mag (V.site i) z *
          (V.height i z - V.d i ω z / V.x i ω z) * w z) z ∂D.law := by
    have e : (V.pick ω i).indicator (fun z => D.mag (V.site i) z *
        (V.height i z - V.d i ω z / V.x i ω z) * w z) = fun z => D.mag (V.site i) z *
          (V.height i z - V.d i ω z * V.share ω i z) * w z := by
      funext z
      by_cases hz : z ∈ V.pick ω i
      · rw [Set.indicator_of_mem hz, (hs z hz).2, div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hz, (h0 z hz).1, mul_zero]
    rw [e, ← integral_const_mul,
      ← integral_add (t1.integrable hD) ((t2.const_mul _).integrable hD)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ V.pick ω i
    · obtain ⟨hx, h⟩ := hs z hz
      simp only [slope, lin, quad, hi, ite_true, h, mul_inv_cancel₀ hx.ne']
      ring
    · simp [(h0 z hz).1]
  have b1 : ∫ z, D.mag (V.site i) z * (2 * (V.d i ω z * V.share ω i z) * w z) ∂D.law ≤
      4 / V.h * ∫ z, V.d i ω z ^ 2 * V.share ω i z ∂D.law +
        V.h / 4 * ∫ z, D.mag (V.site i) z * w z ^ 2 ∂D.law := by
    have e : ∫ z, V.d i ω z ^ 2 * V.share ω i z ∂D.law =
        ∫ z, (V.d i ω z * V.share ω i z) ^ 2 * D.mag (V.site i) z ∂D.law := by
      have h := hV.tower i ω (fun z => (V.d i ω z * V.share ω i z) ^ 2) (by tame_table)
        (hV.knows i ω fun x d => (d * if V.l ≤ x then x⁻¹ else 0) ^ 2)
      refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h.symm
      rcases hV.share_cases ω i z with ⟨-, hx, h⟩ | ⟨-, h⟩ <;> simp only [h]
      · field_simp
      · simp
    rw [e, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((t3.const_mul _).integrable hD) ((t4.const_mul _).integrable hD)]
    refine integral_mono (t1.integrable hD)
      (((t3.const_mul _).add (t4.const_mul _)).integrable hD) fun z => ?_
    have := mul_le_mul_of_nonneg_left (young hV.h_pos (V.d i ω z * V.share ω i z) (w z))
      (hD.mag_nonneg (V.site i) z)
    simp only
    linarith
  have b2 := (le_abs_self _).trans (hV.bound i ω (V.pick ω i) w w' w'' (hV.measurable_pick ω i)
    (hV.knows i ω fun x _ => V.l ≤ x ∧ ω i = true) (fun z hz => hz.1) hw hw'
    (fun z _ z' h h' => hk z z' h h') (V.p / 8) (by positivity))
  have e2 : ∫ z, (V.pick ω i).indicator (fun z => K / (V.p / 8 * V.x i ω z ^ 2) +
      V.p / 8 * (D.two (V.site i) (V.site i) z * w' z ^ 2)) z ∂D.law =
      8 * K / V.p * ∫ z, V.share ω i z ^ 2 ∂D.law +
        V.p / 8 * ∫ z, D.two (V.site i) (V.site i) z * w' z ^ 2 ∂D.law := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((t6.const_mul _).integrable hD) ((t5.const_mul _).integrable hD)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ V.pick ω i
    · obtain ⟨hx, h⟩ := hs z hz
      simp only [Set.indicator_of_mem hz, h]
      field_simp
    · have h : V.share ω i z = 0 := by
        rcases hV.share_cases ω i z with h | h
        exacts [absurd ⟨h.1, hi⟩ hz, h.2]
      simp [Set.indicator_of_notMem hz, h, (h0 z hz).2]
  rw [e2] at b2
  have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 / V.p by positivity)
  rw [e1, hV.cost_split hD tw tw']
  refine (add_le_add b1 b3).trans_eq ?_
  field_simp
  ring

/-- The visit without a successful reading. -/
theorem second_le (hD : D.Valid) (hV : V.Valid D K) (hw : Tame w) (hw' : Tame w')
    (h0 : ∀ z ∈ V.pick ω i, w z = 0) :
    ∫ z, D.mag (V.site i) z * w z * V.slope ω i z ∂D.law ≤
      4 / V.h * ∫ z, ((if ω i then 0 else 1) * (V.d i ω z ^ 2 * V.share ω i z) +
        V.x i ω z * (1 - V.x i ω z * V.share ω i z)) ∂D.law +
          1 / 4 * ∫ z, D.cost (V.site i, V.axes 0) w w' z ∂D.law := by
  have ts := hV.tame_share ω i
  have td := hV.tame_d ω i
  have tx := hV.tame_x ω i
  have tl := hV.tame_slope ω i
  have t1 : Tame fun z => D.mag (V.site i) z * w z * V.slope ω i z := by tame_table
  have t2 : Tame fun z => (if ω i then 0 else 1) * (V.d i ω z * V.share ω i z) ^ 2 +
      (1 - V.x i ω z * V.share ω i z) := by tame_table
  have t3 := t2.mul (hD.tame_mag (V.site i))
  have t4 : Tame fun z => D.mag (V.site i) z * w z ^ 2 := by tame_table
  have e : ∫ z, ((if ω i then 0 else 1) * (V.d i ω z ^ 2 * V.share ω i z) +
      V.x i ω z * (1 - V.x i ω z * V.share ω i z)) ∂D.law =
      ∫ z, ((if ω i then 0 else 1) * (V.d i ω z * V.share ω i z) ^ 2 +
        (1 - V.x i ω z * V.share ω i z)) * D.mag (V.site i) z ∂D.law := by
    have h := hV.tower i ω _ t2 (hV.knows i ω fun x d =>
      (if ω i then 0 else 1) * (d * if V.l ≤ x then x⁻¹ else 0) ^ 2 +
        (1 - x * if V.l ≤ x then x⁻¹ else 0))
    refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h.symm
    rcases hV.share_cases ω i z with ⟨-, hx, h⟩ | ⟨-, h⟩ <;> simp only [h]
    · field_simp
    · ring
  have b : ∫ z, D.mag (V.site i) z * w z * V.slope ω i z ∂D.law ≤
      4 / V.h * ∫ z, ((if ω i then 0 else 1) * (V.d i ω z * V.share ω i z) ^ 2 +
        (1 - V.x i ω z * V.share ω i z)) * D.mag (V.site i) z ∂D.law +
          V.h / 4 * ∫ z, D.mag (V.site i) z * w z ^ 2 ∂D.law := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((t3.const_mul _).integrable hD) ((t4.const_mul _).integrable hD)]
    refine integral_mono_ae (t1.integrable hD)
      (((t3.const_mul _).add (t4.const_mul _)).integrable hD) ?_
    filter_upwards [hD.cube] with z hz
    have hm := hD.mag_nonneg (V.site i) z
    have hh := hV.h_pos
    by_cases hp : z ∈ V.pick ω i
    · rw [h0 z hp]
      have : 0 ≤ 1 - V.x i ω z * V.share ω i z := by
        rcases hV.share_cases ω i z with ⟨-, hx, h⟩ | ⟨-, h⟩ <;> rw [h]
        · rw [mul_inv_cancel₀ hx.ne', sub_self]
        · simp
      have : 0 ≤ (if ω i then (0 : ℝ) else 1) := by split_ifs <;> norm_num
      simp only [mul_zero, zero_mul]
      positivity
    · rcases hV.share_cases ω i z with ⟨hl, hx, h⟩ | ⟨-, h⟩
      · have hi : ω i = false := by
          by_contra hi
          exact hp ⟨hl, by simpa using hi⟩
        have := mul_le_mul_of_nonneg_left (young hh (V.d i ω z * V.share ω i z) (w z)) hm
        simp only [slope, lin, quad, hi, Bool.false_eq_true, ite_false, h,
          mul_inv_cancel₀ hx.ne'] at this ⊢
        linarith
      · have hY : V.height i z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hz _)
        have := mul_le_mul_of_nonneg_left ((young hh (V.height i z) (w z)).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hY (show 0 ≤ 4 / V.h by positivity)) _)) hm
        simp only [slope, lin, quad, h]
        linarith
  rw [e, hV.cost_split hD hw hw']
  have : 0 ≤ ∫ z, D.two (V.site i) (V.site i) z * w' z ^ 2 ∂D.law :=
    integral_nonneg fun z => mul_nonneg (hD.two_nonneg _ _ z) (sq_nonneg _)
  linarith

end Valid

end Visit

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
