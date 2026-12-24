module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Mark
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Second
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Strength
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Curve

/-! The first order in the weight of the third colour is at least half of the
curvature of the plane perpendicular to the field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

/-- The hyperbolic cosine at a reduced argument to second order. -/
theorem cosh_reduced {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) :
    Real.cosh (s * x) ≤ 1 + s ^ 2 * (x ^ 2 / 2) + s ^ 4 * Real.cosh x := by
  have hl := Real.hasSum_cosh (s * x)
  have hr := (Real.hasSum_cosh x).mul_left (s ^ 4)
  have hf : HasSum (fun n : ℕ => if n = 0 then (1:ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0:ℕ) (1:ℝ)
  have hg : HasSum (fun n : ℕ => if n = 1 then s ^ 2 * (x ^ 2 / 2) else 0) (s ^ 2 * (x ^ 2 / 2)) :=
    hasSum_ite_eq (1:ℕ) _
  refine hasSum_le (fun n => ?_) hl ((hf.add hg).add hr)
  have hp : 0 ≤ s ^ 4 * (x ^ (2 * n) / ((2 * n).factorial : ℝ)) := by
    have : 0 ≤ x ^ (2 * n) := by
      rw [pow_mul]
      positivity
    positivity
  match n with
  | 0 =>
    simp only [mul_zero, pow_zero] at hp ⊢
    simpa using hp
  | 1 =>
    have hv : (s * x) ^ (2 * 1) / ((2 * 1).factorial : ℝ) = s ^ 2 * (x ^ 2 / 2) := by
      norm_num [Nat.factorial]
      ring
    rw [hv]
    simpa using hp
  | n + 2 =>
    have h2 : s ^ (2 * (n + 2)) ≤ s ^ 4 := pow_le_pow_of_le_one h0 h1 (by omega)
    have h3 : 0 ≤ x ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ) := by
      rw [pow_mul]
      positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    simp only [mul_pow, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ite_false,
      show n + 2 ≠ 1 by omega, zero_add]
    rw [mul_div_assoc]
    exact h4

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

theorem base_eq (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) :
    base a b c u v J h = ENNReal.ofReal (partition (energy (N := N) a u v J h 0)) := by
  have he : excess (N := N) (I := I) a b c u v J J J = 0 := funext fun σ => excess_self hab σ
  rw [base, colour_spun hab hac hbc hJ hh hJ hh, he, spun, partition]
  have ht (σ : I → Spin N) : twist u v J a b 0 σ = 0 := by simp [twist]
  simp only [ht, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

omit [Fintype I] [Fintype E] [DecidableEq I] in
/-- Equal factors on all edges and field lines. -/
theorem ringWeight_const {C : ℝ} (hC : 0 ≤ C) (l : Ring I E) :
    ringWeight u v (Sum.elim (fun e => J e * C) fun i => h i * C) 0 l =
      ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (C ^ (l.1 + 1)) := by
  have hp : ∏ i, dart (Sum.elim (fun e => J e * C) fun i => h i * C) 0 (l.2 i) =
      (∏ i, dart (Sum.elim J h) 0 (l.2 i)) * ENNReal.ofReal (C ^ (l.1 + 1)) := by
    have hd (d : (E ⊕ I) × Bool) : dart (Sum.elim (fun e => J e * C) fun i => h i * C) 0 d =
        dart (Sum.elim J h) 0 d * ENNReal.ofReal C := by
      simp only [dart, share]
      cases d.1 <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> rw [ENNReal.ofReal_mul' hC] <;> ring
    simp only [hd, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hC]
  rw [ringWeight, ringWeight, loopWeight, loopWeight, hp]
  split_ifs
  · ring
  · rw [zero_mul]

/-- The loops of the third colour with four hyperbolic cosines of the flow still have a
finite integral. -/
theorem colour_cosh_ne_top (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) :
    colour a b c u v J J h 0 (plain u v J h + (evenWeight u v (Sum.elim J h) (Sum.elim α 0) +
      evenWeight u v (Sum.elim J h) (Sum.elim α 0))) ≠ ∞ := by
  let A : ℝ := ∑ e, |α e|
  have hA (e : E) : |α e| ≤ A := Finset.single_le_sum (fun e _ => abs_nonneg (α e)) (Finset.mem_univ e)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun e _ => abs_nonneg _
  let C : ℝ := 5 * Real.exp A
  have hC0 : 0 ≤ C := by positivity
  have hf (l : Ring I E) : |flux α l| ≤ A * (l.1 + 1 : ℕ) := by
    refine (abs_flux_le (S := Finset.univ) (fun e he => absurd (Finset.mem_univ e) he) hA l).trans
      (mul_le_mul_of_nonneg_left ?_ hA0)
    rw [passes]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
    cases (l.2 i).1 <;> simp
  have hw (l : Ring I E) : 1 + 4 * Real.cosh (flux α l) ≤ C ^ (l.1 + 1) := by
    have h1 : Real.cosh (flux α l) ≤ Real.exp |flux α l| := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      have := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg (flux α l)))
      linarith
    have h2 : Real.exp |flux α l| ≤ Real.exp A ^ (l.1 + 1) := by
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr ((hf l).trans_eq (mul_comm _ _))
    have h3 : (1:ℝ) ≤ Real.exp A ^ (l.1 + 1) := one_le_pow₀ (Real.one_le_exp hA0)
    have h4 : (5:ℝ) ≤ 5 ^ (l.1 + 1) := le_self_pow₀ (by norm_num) l.1.succ_ne_zero
    rw [mul_pow]
    nlinarith
  have hle : plain u v J h + (evenWeight u v (Sum.elim J h) (Sum.elim α 0) +
      evenWeight u v (Sum.elim J h) (Sum.elim α 0)) ≤
        plain u v (fun e => J e * C) fun i => h i * C := by
    intro l
    change 2⁻¹ * ringWeight u v (Sum.elim J h) 0 l +
      (ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l)) +
        ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l))) ≤
          2⁻¹ * ringWeight u v (Sum.elim (fun e => J e * C) fun i => h i * C) 0 l
    rw [ringWeight_const hC0]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal (hw l))))
    have h2 : (2⁻¹ : ℝ≥0∞) * 4 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    calc
      _ = 2⁻¹ * ringWeight u v (Sum.elim J h) 0 l + ringWeight u v (Sum.elim J h) 0 l * 2 *
          ENNReal.ofReal (Real.cosh (flux α l)) := by ring
      _ = 2⁻¹ * ringWeight u v (Sum.elim J h) 0 l + ringWeight u v (Sum.elim J h) 0 l * (2⁻¹ * 4) *
          ENNReal.ofReal (Real.cosh (flux α l)) := by rw [h2]
      _ = _ := by ring
  have hm : colour a b c u v J J h 0 (plain u v J h + (evenWeight u v (Sum.elim J h) (Sum.elim α 0) +
      evenWeight u v (Sum.elim J h) (Sum.elim α 0))) ≤
        colour a b c u v J J h 0 (plain u v (fun e => J e * C) fun i => h i * C) :=
    lintegral_mono fun σ => mul_le_mul' le_rfl (mul_le_mul' (soup_mono hle le_rfl 0) le_rfl)
  refine ne_top_of_le_ne_top ?_ hm
  rw [colour_spun hab hac hbc hJ hh (fun e => mul_nonneg (hJ e) hC0) fun i => mul_nonneg (hh i) hC0]
  exact ENNReal.ofReal_ne_top

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
