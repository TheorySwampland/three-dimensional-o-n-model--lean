module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of tables along a common control with one loss of weight.
Here the weight gap and the path parameter are both normalized to one.
The path is parametrized at bounded speed so its length enters in the
coefficient of the integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift

open Set MeasureTheory

private theorem integral_weight {h : ℝ → ℝ} {a t M : ℝ} (ht : 0 ≤ t) (ha : t < a)
    (hM : 0 ≤ M) (hi : IntervalIntegrable h volume 0 t)
    (hb : ∀ u ∈ Icc 0 t, (a - u) ^ 2 * h u ≤ M) :
    (∫ u in (0 : ℝ)..t, h u) ≤ M / (a - t) := by
  let g (u : ℝ) := M * (1 / (a - u) ^ 2)
  have hp (u : ℝ) (hu : u ∈ Icc 0 t) : 0 < a - u := sub_pos.mpr (hu.2.trans_lt ha)
  have hc : ContinuousOn g (Icc 0 t) :=
    continuousOn_const.mul (continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).pow 2) (fun u hu => (sq_pos_of_pos (hp u hu)).ne'))
  have hg := hc.intervalIntegrable_of_Icc (μ := volume) ht
  have hd (u : ℝ) (hu : u ∈ uIcc 0 t) :
      HasDerivAt (fun v => M * (a - v)⁻¹) (g u) u := by
    rw [uIcc_of_le ht] at hu
    simpa only [g, neg_neg] using!
      (((hasDerivAt_id' u).const_sub a).inv (hp u hu).ne').const_mul M
  refine (intervalIntegral.integral_mono_on ht hi hg ?_).trans ?_
  · intro u hu
    rw [show g u = M / (a - u) ^ 2 by simp [g, div_eq_mul_inv],
      le_div_iff₀' (sq_pos_of_pos (hp u hu))]
    exact hb u hu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sub_zero, div_eq_mul_inv]
  exact sub_le_self _ (mul_nonneg hM (inv_nonneg.mpr (ht.trans ha.le)))

private theorem gap_square {r t : ℝ} (hr : r ≤ 1) (ht : 0 ≤ t) (h : t < 2 * r) :
    (2 * r - t) ^ 2 ≤ 4 := by
  have hu : 2 * r - t ≤ 2 := by linarith only [hr, ht]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr h.le) hu 2).trans_eq (by norm_num)

/-- The loss of the reciprocal gap between table weights is harmless
on a short path. The bound at the last weight is independent of the
initial uniform bound over the intermediate weights. -/
theorem table_bound {H : ℝ → ℝ → ℝ} {A B q : ℝ} (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hshort : q ≤ 1 / 16)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (H r) (Icc 0 1))
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H r t ∧ H r t ≤ B)
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
      H r t ≤ A + q / (r - s) * (∫ u in (0 : ℝ)..t, H s u)) :
    ∀ t ∈ Icc (0 : ℝ) 1, H 1 t ≤ 8 * A := by
  let S := {z : ℝ | ∃ r ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      t < 2 * r ∧ z = (2 * r - t) ^ 2 * H r t}
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hS : (2 * 1 - 0) ^ 2 * H 1 0 ∈ S := ⟨1, h1, 0, h0, by norm_num, rfl⟩
  have hB : BddAbove S := by
    refine ⟨4 * B, ?_⟩
    rintro z ⟨r, hr, t, ht, he, rfl⟩
    obtain ⟨hp, hu⟩ := hb r hr t ht
    exact mul_le_mul (gap_square hr.2 ht.1 he) hu hp (by norm_num)
  let M := sSup S
  have hM : 0 ≤ M :=
    (mul_nonneg (sq_nonneg _) (hb 1 h1 0 h0).1).trans (le_csSup hB hS)
  have hbound : M ≤ 4 * A + 8 * q * M := by
    apply csSup_le ⟨_, hS⟩
    rintro z ⟨r, hr, t, ht, he, rfl⟩
    let s := (2 * r + t) / 4
    have hs : s ∈ Ioo 0 r := by
      unfold s
      constructor <;> linarith only [he, ht.1]
    have hst : t < 2 * s := by unfold s; linarith only [he]
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
    have hi := ((hc s hs').mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have hu : (∫ u in (0 : ℝ)..t, H s u) ≤ M / (2 * s - t) := by
      apply integral_weight ht.1 hst hM hi
      intro u hv
      exact le_csSup hB ⟨s, hs', u, ⟨hv.1, hv.2.trans ht.2⟩, hv.2.trans_lt hst, rfl⟩
    have hgap := sub_pos.mpr hs.2
    have hstep := (h r hr s hs t ht).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hu (div_nonneg hq hgap.le)))
    apply (mul_le_mul_of_nonneg_left hstep (sq_nonneg (2 * r - t))).trans
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (gap_square hr.2 ht.1 he) hA) ?_
    have hgap' := sub_pos.mpr hst
    apply le_of_eq
    field_simp
    unfold s
    ring
  have hu : M ≤ 8 * A := by
    linarith only [hbound, mul_le_mul_of_nonneg_right hshort hM]
  intro t ht
  have he : 1 ≤ 2 * 1 - t := by linarith only [ht.2]
  refine (le_mul_of_one_le_left (hb 1 h1 t ht).1 (one_le_pow₀ (n := 2) he)).trans ?_
  exact (le_csSup hB ⟨1, h1, t, ht, by linarith only [ht.2], rfl⟩).trans hu

/-- Subtract the two controls. Their common initial and accumulated
errors are bounded by `S`. The reference contributes `C * d` to the
table and only `ρ * d` to the drift. Thus the larger reference error
reaches the drift multiplied by the path length. -/
theorem table_discrepancy {E : Type*} [NormedAddCommGroup E] {g b : ℝ → E}
    {H : ℝ → ℝ → ℝ} {k : ℕ} {C B ρ w d L D : ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (hL : 0 ≤ L) (hshort : C * L ≤ 1 / 16)
    (hD : IsLUB ((fun t => ‖g t - b t‖) '' Icc (0 : ℝ) 1) D)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (H r) (Icc 0 1))
    (hb : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ H r t ∧ H r t ≤ B)
    (h : let S := C * (w ^ 2 + L ^ (k+1)) + C * L * (d + D)
         (∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
           H r t ≤ S + C * d + C * L / (r - s) * (∫ u in (0 : ℝ)..t, H s u)) ∧
         ∀ t ∈ Icc (0 : ℝ) 1,
           ‖g t - b t‖ ≤ S + ρ * d + C * L * (∫ u in (0 : ℝ)..t, H 1 u)) :
    ‖g 1 - b 1‖ ≤ D ∧
      D ≤ ρ * d + (2 * C + 8 * C ^ 2) * (w ^ 2 + L ^ (k+1)) +
        (2 * C + 8 * C ^ 2) * L * (d + D) := by
  have hend : ‖g 1 - b 1‖ ≤ D := hD.1 ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans hend
  let S := C * (w ^ 2 + L ^ (k+1)) + C * L * (d + D)
  have hS : 0 ≤ S := by unfold S; positivity
  have hq := mul_nonneg hC hL
  have hA : 0 ≤ S + C * d := add_nonneg hS (mul_nonneg hC hd)
  have hu := table_bound hA hq hshort hc hb h.1
  have hsup : D ≤ S + ρ * d + C * L * (8 * (S + C * d)) := by
    apply hD.2
    rintro y ⟨t, ht, rfl⟩
    apply (h.2 t ht).trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hq)
    have hm := ((hc 1 ⟨zero_lt_one, le_rfl⟩).mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc
      (μ := volume) ht.1
    have hi := intervalIntegral.integral_mono_on ht.1 hm intervalIntegrable_const
      (fun u hv => hu u ⟨hv.1, hv.2.trans ht.2⟩)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
    exact hi.trans (mul_le_of_le_one_left (by positivity) ht.2)
  refine ⟨hend, ?_⟩
  have hsmall := mul_le_mul_of_nonneg_right hshort hS
  unfold S at hsup hsmall hS
  linarith only [hsup, hsmall, hS,
    mul_nonneg (sq_nonneg C) (add_nonneg (sq_nonneg w) (pow_nonneg hL (k+1))),
    mul_nonneg (mul_nonneg (sq_nonneg C) hL) hD₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift
