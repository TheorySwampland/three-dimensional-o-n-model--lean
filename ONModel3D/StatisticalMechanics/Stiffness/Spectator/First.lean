module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Perp
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Whole
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Upper

/-! First-order terms of the two rotations in the gas of all colours. The squared flow
of the loops of the third colour is exactly the perpendicular curvature, and the
parallel curvature is at most the squared flow of the loops of the rotated plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J₀ J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

/-- Weights growing at most exponentially in the length have a finite gas. -/
theorem gas_ne_top (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {C : ℝ} (hC : 0 ≤ C) {ρ : Ring I E → ℝ≥0∞}
    (hρ : ∀ l, ρ l ≤ whole u v J h l * ENNReal.ofReal (C ^ (l.1 + 1))) :
    gas u v ρ (moments (N := N) a b c u v J₀) ≠ ∞ := by
  have hJ' (e : E) : 0 ≤ J e * C := mul_nonneg (hJ e) hC
  have hh' (i : I) : 0 ≤ h i * C := mul_nonneg (hh i) hC
  have hle : ρ ≤ whole u v (fun e => J e * C) fun i => h i * C := by
    intro l
    refine (hρ l).trans (le_of_eq ?_)
    simp only [whole, Pi.add_apply, free, plain, ringWeight_const hC]
    split_ifs <;> ring
  refine ne_top_of_le_ne_top ?_ (soup_mono (F := moments (N := N) a b c u v J₀) hle le_rfl 0)
  have h1 := colour_whole (N := N) (u := u) (v := v) (J₀ := J₀) hab hac hbc hJ' hh'
    (plain u v (fun e => J e * C) fun i => h i * C)
  rw [colour_spun hab hac hbc hJ' hh' hJ' hh'] at h1
  exact h1.symm.trans_ne ENNReal.ofReal_ne_top

theorem base_whole (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) : gas u v (whole u v J h) (moments (N := N) a b c u v J) =
      ENNReal.ofReal (partition (energy (N := N) a u v J h 0)) := by
  rw [← base_eq hab hac hbc hJ hh, base, colour_whole hab hac hbc hJ hh]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem abs_flux_length (α : E → ℝ) (l : Ring I E) :
    |flux α l| ≤ (∑ e, |α e|) * (l.1 + 1 : ℕ) := by
  have hA (e : E) : |α e| ≤ ∑ e, |α e| :=
    Finset.single_le_sum (fun e _ => abs_nonneg (α e)) (Finset.mem_univ e)
  refine (abs_flux_le (S := Finset.univ) (fun e he => absurd (Finset.mem_univ e) he) hA l).trans
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun e _ => abs_nonneg _))
  rw [passes]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  cases (l.2 i).1 <;> simp

omit [Fintype I] [DecidableEq I] in
theorem cosh_flux_le (α : E → ℝ) (l : Ring I E) : 1 + 2 * Real.cosh (flux α l) ≤
    (3 * Real.exp (∑ e, |α e|)) ^ (l.1 + 1) := by
  have h1 : Real.cosh (flux α l) ≤ Real.exp |flux α l| := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.mpr (neg_le_self (abs_nonneg (flux α l)))
    linarith
  have h2 : Real.exp |flux α l| ≤ Real.exp (∑ e, |α e|) ^ (l.1 + 1) := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr ((abs_flux_length α l).trans_eq (mul_comm _ _))
  have h3 : (1:ℝ) ≤ Real.exp (∑ e, |α e|) ^ (l.1 + 1) :=
    one_le_pow₀ (Real.one_le_exp (Finset.sum_nonneg fun e _ => abs_nonneg _))
  have h4 : (3:ℝ) ≤ 3 ^ (l.1 + 1) := le_self_pow₀ (by norm_num) l.1.succ_ne_zero
  rw [mul_pow]
  nlinarith

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem powered_two (l : Ring I E) : powered u v J h α 2 l =
    ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (flux α l ^ 2 / 2) := by
  rw [powered, plain, div_eq_inv_mul, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  ring

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem even_eq_tilt (α : E → ℝ) : evenWeight u v (Sum.elim J h) (Sum.elim α 0) =
    ringWeight u v (Sum.elim J h) 0 + tilt u v J h α := by
  funext l
  change ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l)) =
    ringWeight u v (Sum.elim J h) 0 l + ringWeight u v (Sum.elim J h) 0 l *
      ENNReal.ofReal (Real.cosh (flux α l) - 1)
  have h1 : ENNReal.ofReal (Real.cosh (flux α l)) = 1 + ENNReal.ofReal (Real.cosh (flux α l) - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
      (sub_nonneg.mpr (Real.one_le_cosh _)), add_sub_cancel]
  rw [h1, mul_add, mul_one]

/-- The parallel curvature is at most the squared flow of the loops of one rotated plane. -/
theorem parallel_le (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) :
    ENNReal.ofReal (partition (energy (N := N) a u v J h 0) *
        (curvature u v J a b (energy (N := N) a u v J h 0) α / 2)) ≤
      insertion a b c u v J J h (powered u v J h α 2) := by
  let Z := partition (energy (N := N) a u v J h 0)
  let κ₂ := evenWeight u v (Sum.elim J h) (Sum.elim α 0)
  let Ω := moments (N := N) a b c u v J
  let C := gas u v (whole u v J h + (κ₂ + κ₂)) Ω
  have hC : C ≠ ∞ := by
    refine gas_ne_top hab hac hbc hJ hh (C := 3 * Real.exp (∑ e, |α e|)) (by positivity) fun l => ?_
    have h1 := ENNReal.ofReal_le_ofReal (cosh_flux_le α l)
    have hc := (Real.cosh_pos (flux α l)).le
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h1
    refine le_trans ?_ (mul_le_mul' le_rfl h1)
    have h2 : ringWeight u v (Sum.elim J h) 0 l ≤ whole u v J h l := le_add_of_nonneg_right zero_le
    calc
      _ = whole u v J h l + ringWeight u v (Sum.elim J h) 0 l *
          (2 * ENNReal.ofReal (Real.cosh (flux α l))) := by
        change whole u v J h l + (ringWeight u v (Sum.elim J h) 0 l *
          ENNReal.ofReal (Real.cosh (flux α l)) + ringWeight u v (Sum.elim J h) 0 l *
            ENNReal.ofReal (Real.cosh (flux α l))) = _
        ring
      _ ≤ whole u v J h l + whole u v J h l * (2 * ENNReal.ofReal (Real.cosh (flux α l))) :=
        add_le_add le_rfl (mul_le_mul' h2 le_rfl)
      _ = _ := by ring
  have hZ : 0 < Z := LeeYang.partition_pos (FixedCenter.Large.Plane.continuous_energy continuous_const)
  refine coefficient_le hZ.le (C := 3 * C) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC) fun q hq0 hq1 => ?_
  let s := Real.sqrt q
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0.le
  have hs4 : s ^ 4 = q ^ 2 := by rw [← hs2]; ring
  have hlow := curvature_le_spun (u := u) (v := v) (U := 0) hab hJ hh (fun _ _ => rfl)
    continuous_const fun e => s * α e
  rw [curvature_smul, hs2] at hlow
  let κ₁ := tilt u v J h fun e => s * α e
  have hb := tilt_bounds (u := u) (v := v) (J := J) (h := h) (α := α) hs0 hs1
  rw [hs2, hs4] at hb
  have hm1 : insertion (N := N) a b c u v J J h κ₁ ≤
      ENNReal.ofReal q * insertion a b c u v J J h (powered u v J h α 2) +
        ENNReal.ofReal (q ^ 2) * C := by
    refine (insertion_mono fun l => (hb l).2.2).trans ?_
    change insertion a b c u v J J h ((fun l => ENNReal.ofReal q * powered u v J h α 2 l) +
      fun l => ENNReal.ofReal (q ^ 2) * κ₂ l) ≤ _
    rw [insertion_add, insertion_const_mul, insertion_const_mul]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
    have h2 : whole u v J h + κ₂ ≤ whole u v J h + (κ₂ + κ₂) := fun l =>
      add_le_add le_rfl (le_add_of_nonneg_left zero_le)
    exact (le_add_of_nonneg_left zero_le).trans (insertion_le h2)
  have hex : excess (N := N) (I := I) a b c u v J J J = 0 := funext fun σ => excess_self hab σ
  have hspun : ENNReal.ofReal (spun (N := N) a b u v J (energy a u v J h 0) fun e => s * α e) =
      gas u v (whole u v J h + κ₁) Ω := by
    have h1 := colour_spun (N := N) (u := u) (v := v) (J₀ := J) (t := fun e => s * α e)
      hab hac hbc hJ hh hJ hh
    rw [hex] at h1
    rw [← h1, colour_gas hab hac hbc hJ hh, gas_even, even_eq_tilt, whole]
    refine congrArg (fun ρ => gas u v ρ Ω) ?_
    rw [add_right_comm]
  calc
    _ ≤ ENNReal.ofReal (spun a b u v J (energy a u v J h 0) fun e => s * α e) :=
      ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by simp only [Z]; ring)) hlow)
    _ = gas u v (whole u v J h + κ₁) Ω := hspun
    _ ≤ gas u v (whole u v J h) Ω + insertion a b c u v J J h κ₁ + 2 * ENNReal.ofReal q ^ 2 * C :=
      soup_second (fun l => (hb l).1) fun l => (hb l).2.1
    _ ≤ gas u v (whole u v J h) Ω + (ENNReal.ofReal q *
        insertion a b c u v J J h (powered u v J h α 2) + ENNReal.ofReal (q ^ 2) * C) +
          2 * ENNReal.ofReal q ^ 2 * C := add_le_add (add_le_add le_rfl hm1) le_rfl
    _ = _ := by
      rw [base_whole hab hac hbc hJ hh, ← ENNReal.ofReal_pow hq0.le]
      ring

/-- The squared flow of the third colour is at most the perpendicular curvature. -/
theorem mark_le_perp (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) : mark a b c u v J h (powered u v J h α 2) ≤
      ENNReal.ofReal (partition (energy (N := N) a u v J h 0) *
        (curvature u v J b c (energy (N := N) a u v J h 0) α / 2)) := by
  let Z := partition (energy (N := N) a u v J h 0)
  have hH : Continuous (energy (N := N) a u v J h 0) :=
    FixedCenter.Large.Plane.continuous_energy continuous_const
  have hZ : 0 < Z := LeeYang.partition_pos hH
  obtain ⟨C,hC,hu⟩ := exists_spun_upper (u := u) (v := v) hbc hJ hH α
  refine le_coefficient hZ (C := Z * C) (mul_nonneg hZ.le hC) fun q hq0 hq1 => ?_
  let s := Real.sqrt q
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0.le
  have hs4 : s ^ 4 = q ^ 2 := by rw [← hs2]; ring
  have h1 := hu s (Real.sqrt_nonneg _) hs1
  rw [hs2, hs4] at h1
  have h2 : (fun l => ENNReal.ofReal q * powered u v J h α 2 l) ≤ tilt u v J h fun e => s * α e := by
    intro l
    change ENNReal.ofReal q * powered u v J h α 2 l ≤ _
    rw [powered_two, tilt, flux_smul, mul_left_comm, ← ENNReal.ofReal_mul hq0.le]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have h3 := one_add_sq_le_cosh (s * flux α l)
    rw [mul_pow, hs2] at h3
    linarith
  rw [← mark_const_mul]
  calc
    _ ≤ base a b c u v J h + mark a b c u v J h (tilt u v J h fun e => s * α e) := by
      rw [base_eq hab hac hbc hJ hh]
      exact add_le_add le_rfl (mark_mono h2)
    _ ≤ colour a b c u v J J h 0 (plain u v J h + tilt u v J h fun e => s * α e) :=
      add_mark_le hJ hh le_rfl
    _ = _ := colour_second hab hac hbc hJ hh _
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h1.trans_eq (by simp only [Z]; ring))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
