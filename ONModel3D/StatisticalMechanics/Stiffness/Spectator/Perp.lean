module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Small
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Limit

/-! The marked integral of the squared flow of the third colour bounds half of the
curvature of the plane perpendicular to the field -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- The loops of the third colour weighted by a power of their flow. -/
def powered (u v : E → I) (J : E → ℝ) (h : I → ℝ) (α : E → ℝ) (n : ℕ) (l : Ring I E) : ℝ≥0∞ :=
  plain u v J h l * ENNReal.ofReal (flux α l ^ n)

theorem cosh_reduced_sub {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x : ℝ) :
    Real.cosh (s * x) - 1 ≤ s ^ 2 * Real.cosh x := by
  have hone : HasSum (fun n : ℕ => if n = 0 then (1:ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0:ℕ) (1:ℝ)
  have h4 : Real.cosh (s * x) ≤ 1 + s ^ 2 * Real.cosh x := by
    refine hasSum_le (fun n => ?_) (Real.hasSum_cosh (s * x))
      (hone.add ((Real.hasSum_cosh x).mul_left (s ^ 2)))
    have hp : 0 ≤ x ^ (2 * n) / ((2 * n).factorial : ℝ) := by
      rw [pow_mul]
      positivity
    by_cases hn : n = 0
    · subst hn
      simpa using sq_nonneg s
    · have h5 : s ^ (2 * n) ≤ s ^ 2 := pow_le_pow_of_le_one h0 h1 (by omega)
      simp only [hn, ite_false, zero_add, mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right h5 hp
  linarith

omit [Fintype I] [Fintype E] in
/-- The weight of a small rotation to first and to second order. -/
theorem tilt_bounds {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (l : Ring I E) :
    tilt u v J h (fun e => s * α e) l ≤
      ENNReal.ofReal (s ^ 2) * evenWeight u v (Sum.elim J h) (Sum.elim α 0) l ∧
    tilt u v J h (fun e => s * α e) l ≤ evenWeight u v (Sum.elim J h) (Sum.elim α 0) l ∧
    tilt u v J h (fun e => s * α e) l ≤ ENNReal.ofReal (s ^ 2) * powered u v J h α 2 l +
      ENNReal.ofReal (s ^ 4) * evenWeight u v (Sum.elim J h) (Sum.elim α 0) l := by
  have hs4 : 0 ≤ s ^ 4 := by positivity
  have hs2 : 0 ≤ s ^ 2 := by positivity
  have hr : tilt u v J h (fun e => s * α e) l ≤
      ENNReal.ofReal (s ^ 2) * evenWeight u v (Sum.elim J h) (Sum.elim α 0) l := by
    simp only [tilt, flux_smul, evenWeight]
    rw [mul_left_comm, ← ENNReal.ofReal_mul hs2]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (cosh_reduced_sub h0.le h1 _))
  refine ⟨hr,hr.trans ((mul_le_mul' (ENNReal.ofReal_le_one.mpr (pow_le_one₀ h0.le h1))
    le_rfl).trans_eq (one_mul _)),?_⟩
  simp only [tilt, flux_smul, evenWeight, powered, plain]
  have h2 := cosh_reduced h0.le h1 (flux α l)
  have h3 : Real.cosh (s * flux α l) - 1 ≤ 2⁻¹ * (s ^ 2 * flux α l ^ 2) +
      s ^ 4 * Real.cosh (flux α l) := by linarith
  refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h3)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hs4 (Real.cosh_pos _).le),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hs2, ENNReal.ofReal_mul hs4,
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  change ringWeight u v (Sum.elim J h) 0 l * (_ + _ * ENNReal.ofReal (Real.cosh (flux α l))) = _ +
    _ * (_ * ENNReal.ofReal (Real.cosh (flux α l)))
  ring

variable [DecidableEq I]

/-- The squared flow of the third colour carries half of the perpendicular curvature. -/
theorem perp_le_mark (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) :
    ENNReal.ofReal (partition (energy (N := N) a u v J h 0) *
        (curvature u v J b c (energy (N := N) a u v J h 0) α / 2)) ≤
      mark a b c u v J h (powered u v J h α 2) := by
  let Z := partition (energy (N := N) a u v J h 0)
  let κ₂ := evenWeight u v (Sum.elim J h) (Sum.elim α 0)
  let C := colour (N := N) a b c u v J J h 0 (plain u v J h + (κ₂ + κ₂))
  have hC : C ≠ ∞ := colour_cosh_ne_top hab hac hbc hJ hh α
  have hZ : 0 < Z := LeeYang.partition_pos (FixedCenter.Large.Plane.continuous_energy continuous_const)
  have hU : Visible hbc (projection (N := N) h a) := fun σ x => by
    simp only [projection, place_other hbc σ x _ a hab hac]
  have e3 : energy (N := N) b u v J 0 (projection h a) = energy a u v J h 0 := by
    funext σ
    simp [FixedCenter.Large.Plane.energy, projection]
  refine coefficient_le hZ.le (C := 3 * C) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC) fun q hq0 hq1 => ?_
  let s := Real.sqrt q
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0.le
  have hs4 : s ^ 4 = q ^ 2 := by rw [← hs2]; ring
  have hlow := curvature_le_spun (u := u) (v := v) (J := J) (h := 0) hbc hJ (fun _ => le_rfl) hU
    (continuous_projection h a) fun e => s * α e
  rw [e3, curvature_smul, hs2] at hlow
  let κ₁ := tilt u v J h fun e => s * α e
  have hb := tilt_bounds (u := u) (v := v) (J := J) (h := h) (α := α) hs0 hs1
  rw [hs2, hs4] at hb
  have hm1 : mark (N := N) a b c u v J h κ₁ ≤
      ENNReal.ofReal q * mark a b c u v J h (powered u v J h α 2) + ENNReal.ofReal (q ^ 2) * C := by
    refine (mark_mono fun l => (hb l).2.2).trans ?_
    change mark a b c u v J h ((fun l => ENNReal.ofReal q * powered u v J h α 2 l) +
      fun l => ENNReal.ofReal (q ^ 2) * κ₂ l) ≤ _
    rw [mark_add, mark_const_mul, mark_const_mul]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
    have h2 : plain u v J h + κ₂ ≤ plain u v J h + (κ₂ + κ₂) := fun l =>
      add_le_add le_rfl (le_add_of_nonneg_left zero_le)
    exact (le_add_of_nonneg_left zero_le).trans (add_mark_le hJ hh h2)
  calc
    _ ≤ ENNReal.ofReal (spun b c u v J (energy a u v J h 0) fun e => s * α e) :=
      ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by simp only [Z]; ring)) hlow)
    _ = colour a b c u v J J h 0 (plain u v J h + κ₁) := (colour_second hab hac hbc hJ hh _).symm
    _ ≤ base a b c u v J h + mark a b c u v J h κ₁ + 2 * ENNReal.ofReal q ^ 2 * C :=
      colour_le_mark (fun l => (hb l).1) fun l => (hb l).2.1
    _ ≤ base a b c u v J h + (ENNReal.ofReal q * mark a b c u v J h (powered u v J h α 2) +
        ENNReal.ofReal (q ^ 2) * C) + 2 * ENNReal.ofReal q ^ 2 * C :=
      add_le_add (add_le_add le_rfl hm1) le_rfl
    _ = _ := by
      rw [base_eq hab hac hbc hJ hh, ← ENNReal.ofReal_pow hq0.le]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
