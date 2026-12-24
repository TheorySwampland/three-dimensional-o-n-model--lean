module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Contact

/-! The number of passages of one edge in the gas of all colours -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open LayerBridge.Capacity (exchange)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

omit [Fintype I] in
theorem axisEnergy_stronger (c : Fin N) (e : E) (q : ℝ) (σ : I → Spin N) :
    axisEnergy c u v (stronger {e} q J) σ = axisEnergy c u v J σ +
      (Real.exp q - 1) * (J e * ((σ (u e)).val c * (σ (v e)).val c)) := by
  classical
  have h1 (e' : E) : stronger {e} q J e' * ((σ (u e')).val c * (σ (v e')).val c) =
      J e' * ((σ (u e')).val c * (σ (v e')).val c) + if e' = e then
        (Real.exp q - 1) * (J e * ((σ (u e)).val c * (σ (v e)).val c)) else 0 := by
    by_cases he : e' = e
    · subst he
      simp only [stronger, Finset.mem_singleton, ite_true]
      ring
    · simp [stronger, he]
  simp only [axisEnergy, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable [DecidableEq I]

/-- The integral without rotation with separate couplings of the third colour. -/
theorem colour_partition (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {J₀ J₁ : E → ℝ}
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hJ₁ : ∀ e, 0 ≤ J₁ e) :
    colour a b c u v J₀ J h 0 (plain u v J₁ h) = ENNReal.ofReal (partition fun σ : I → Spin N =>
      rest a b c u v J₀ σ + axisEnergy a u v J σ + axisEnergy b u v J σ + axisEnergy c u v J₁ σ +
        projection h a σ) := by
  rw [colour_spun hab hac hbc hJ hh hJ₁ hh, spun, partition]
  have ht (σ : I → Spin N) : twist u v J a b 0 σ = 0 := by simp [twist]
  have he (σ : I → Spin N) : energy a u v J h (excess a b c u v J₀ J₁ J) σ =
      rest a b c u v J₀ σ + axisEnergy a u v J σ + axisEnergy b u v J σ + axisEnergy c u v J₁ σ +
        projection h a σ := by
    rw [FixedCenter.Large.Plane.energy, excess, exchange_visible hab]
    ring
  simp only [ht, Complex.exp_zero, one_mul, he]
  rw [integral_complex_ofReal, Complex.ofReal_re]

omit [DecidableEq I] in
theorem energy_split (hab : a ≠ b) (σ : I → Spin N) : energy a u v J h 0 σ =
    rest a b c u v J σ + axisEnergy a u v J σ + axisEnergy b u v J σ + axisEnergy c u v J σ +
      projection h a σ := by
  rw [FixedCenter.Large.Plane.energy, exchange_visible hab, visibleExchange_eq (c := c) hab,
    Pi.zero_apply]
  ring

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem ringWeight_stronger (e : E) (q : ℝ) (l : Ring I E) :
    ringWeight u v (Sum.elim (stronger {e} q J) h) 0 l =
      ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.exp (q * passes {e} l)) := by
  classical
  rw [← passage_exp {e} q l]
  exact ringWeight_mul (fun e' => by split_ifs <;> positivity) l

/-- The loops of the rotated plane pass an edge at most as often as its contact energy. -/
theorem passes_le_contact (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (e : E) :
    insertion (N := N) a b c u v J J h (fun l => ringWeight u v (Sum.elim J h) 0 l *
        ENNReal.ofReal (passes {e} l)) ≤
      ENNReal.ofReal (partition (energy (N := N) a u v J h 0) *
        mean (energy a u v J h 0) fun σ => J e * contact a b (σ (u e)) (σ (v e))) := by
  let H := energy (N := N) a u v J h 0
  let X (σ : I → Spin N) := J e * contact a b (σ (u e)) (σ (v e))
  have hH : Continuous H := FixedCenter.Large.Plane.continuous_energy continuous_const
  have hX : Continuous X := continuous_const.mul (((continuous_axis _ a).mul (continuous_axis _ a)).add
    ((continuous_axis _ b).mul (continuous_axis _ b)))
  obtain ⟨C,hC,hu⟩ := exists_partition_bounds hH hX
  refine le_coefficient (LeeYang.partition_pos hH) hC fun q hq0 hq1 => ?_
  have hJ' (e' : E) : 0 ≤ stronger {e} q J e' := (hJ e').trans (le_stronger {e} hq0.le hJ e')
  have h1 := colour_partition (N := N) (u := u) (v := v) (J₀ := J) (J₁ := J) hab hac hbc hJ' hh hJ
  have he (σ : I → Spin N) : rest a b c u v J σ + axisEnergy a u v (stronger {e} q J) σ +
      axisEnergy b u v (stronger {e} q J) σ + axisEnergy c u v J σ + projection h a σ =
        H σ + (Real.exp q - 1) * X σ := by
    simp only [H, X]
    rw [axisEnergy_stronger, axisEnergy_stronger, energy_split (c := c) hab, contact]
    ring
  simp only [he] at h1
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hu q hq0.le hq1).2)
  rw [← h1, colour_whole hab hac hbc hJ' hh, ← base_whole hab hac hbc hJ hh, ← insertion_const_mul]
  refine insertion_le fun l => ?_
  change ringWeight u v (Sum.elim J h) 0 l + free u v (plain u v J h) l + ENNReal.ofReal q *
    (ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (passes {e} l)) ≤
      ringWeight u v (Sum.elim (stronger {e} q J) h) 0 l + free u v (plain u v J h) l
  rw [add_right_comm]
  refine add_le_add ?_ le_rfl
  rw [ringWeight_stronger]
  refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
    (Real.add_one_le_exp (q * passes {e} l))))
  rw [ENNReal.ofReal_add (mul_nonneg hq0.le (passes_nonneg _ _)) zero_le_one, ENNReal.ofReal_one,
    ENNReal.ofReal_mul hq0.le]
  ring

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem passes_le_length (S : Finset E) (l : Ring I E) : passes S l ≤ (l.1 + 1 : ℕ) := by
  classical
  rw [passes]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq (by simp)
  cases (l.2 i).1 with
  | inl e =>
    simp only [Sum.elim_inl]
    split_ifs <;> simp
  | inr i => simp

/-- The loops of the third colour pass an edge at least as often as the energy of the
third component on this edge. -/
theorem energy_le_passes (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) (e : E) :
    ENNReal.ofReal (partition (energy (N := N) a u v J h 0) *
        mean (energy a u v J h 0) fun σ => J e * ((σ (u e)).val c * (σ (v e)).val c)) ≤
      mark a b c u v J h fun l => plain u v J h l * ENNReal.ofReal (passes {e} l) := by
  let H := energy (N := N) a u v J h 0
  let X (σ : I → Spin N) := J e * ((σ (u e)).val c * (σ (v e)).val c)
  have hH : Continuous H := FixedCenter.Large.Plane.continuous_energy continuous_const
  have hX : Continuous X := continuous_const.mul ((continuous_axis _ c).mul (continuous_axis _ c))
  obtain ⟨C,hC,hu⟩ := exists_partition_bounds hH hX
  let κ₂ (l : Ring I E) : ℝ≥0∞ := plain u v J h l * ENNReal.ofReal (Real.exp (3 * passes {e} l))
  let G := colour (N := N) a b c u v J J h 0 (plain u v J h + (κ₂ + κ₂))
  have hG : G ≠ ∞ := by
    simp only [G]
    rw [colour_whole hab hac hbc hJ hh]
    refine gas_ne_top hab hac hbc hJ hh (C := 3 * Real.exp 3) (by positivity) fun l => ?_
    have h1 : 1 + 2 * Real.exp (3 * passes {e} l) ≤ (3 * Real.exp 3) ^ (l.1 + 1) := by
      have h2 : Real.exp (3 * passes {e} l) ≤ Real.exp 3 ^ (l.1 + 1) := by
        rw [← Real.exp_natCast_mul]
        exact Real.exp_le_exp.mpr (by nlinarith [passes_le_length {e} l])
      have h3 : (1:ℝ) ≤ Real.exp 3 ^ (l.1 + 1) := one_le_pow₀ (Real.one_le_exp (by norm_num))
      have h4 : (3:ℝ) ≤ 3 ^ (l.1 + 1) := le_self_pow₀ (by norm_num) l.1.succ_ne_zero
      rw [mul_pow]
      nlinarith
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
    refine le_trans ?_ (mul_le_mul' le_rfl h2)
    simp only [whole, Pi.add_apply, free, κ₂]
    split_ifs
    · rw [add_mul]
      refine add_le_add (le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)) (le_of_eq ?_)
      ring
    · exact le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le)
  refine coefficient_le (LeeYang.partition_pos hH).le (C := ENNReal.ofReal C + 3 * G)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofNat_ne_top hG⟩)
      fun q hq0 hq1 => ?_
  have hJ' (e' : E) : 0 ≤ stronger {e} q J e' := (hJ e').trans (le_stronger {e} hq0.le hJ e')
  have h1 := colour_partition (N := N) (u := u) (v := v) (J₀ := J) (J := J)
    (J₁ := stronger {e} q J) hab hac hbc hJ hh hJ'
  have he (σ : I → Spin N) : rest a b c u v J σ + axisEnergy a u v J σ +
      axisEnergy b u v J σ + axisEnergy c u v (stronger {e} q J) σ + projection h a σ =
        H σ + (Real.exp q - 1) * X σ := by
    simp only [H, X]
    rw [axisEnergy_stronger, energy_split (c := c) hab]
    ring
  simp only [he] at h1
  let κ₁ (l : Ring I E) : ℝ≥0∞ := plain u v J h l * ENNReal.ofReal (Real.exp (q * passes {e} l) - 1)
  have hκ : plain u v (stronger {e} q J) h = plain u v J h + κ₁ := by
    funext l
    have h2 : 0 ≤ Real.exp (q * passes {e} l) - 1 := sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hq0.le (passes_nonneg _ _)))
    change 2⁻¹ * ringWeight u v (Sum.elim (stronger {e} q J) h) 0 l =
      2⁻¹ * ringWeight u v (Sum.elim J h) 0 l + 2⁻¹ * ringWeight u v (Sum.elim J h) 0 l *
        ENNReal.ofReal (Real.exp (q * passes {e} l) - 1)
    rw [ringWeight_stronger, ← mul_one_add, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h2,
      add_sub_cancel]
    ring
  have hs (l : Ring I E) : Real.exp (q * passes {e} l) - 1 ≤ q * passes {e} l +
      q ^ 2 * Real.exp (3 * passes {e} l) ∧
        Real.exp (q * passes {e} l) - 1 ≤ q * Real.exp (3 * passes {e} l) := by
    have hn := passes_nonneg {e} l
    let n := passes {e} l
    have h2 := exp_second (q * n)
    have h3 : Real.exp |q * n| ≤ Real.exp n := Real.exp_le_exp.mpr (by
      rw [abs_of_nonneg (mul_nonneg hq0.le hn)]
      exact mul_le_of_le_one_left hn hq1)
    have h4 : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
    have h5 : n ^ 2 * Real.exp n ≤ Real.exp (3 * n) := by
      calc
        _ ≤ Real.exp n ^ 2 * Real.exp n := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hn h4 2) (Real.exp_pos _).le
        _ = _ := by
          rw [← pow_succ, ← Real.exp_natCast_mul]
          norm_num
    have h6 : (q * n) ^ 2 * Real.exp |q * n| ≤ q ^ 2 * Real.exp (3 * n) := by
      calc
        _ ≤ (q * n) ^ 2 * Real.exp n := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = q ^ 2 * (n ^ 2 * Real.exp n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sq_nonneg q)
    have h7 : Real.exp (q * n) - 1 ≤ q * n * Real.exp (q * n) := by
      have h8 := Real.add_one_le_exp (-(q * n))
      have h9 : Real.exp (-(q * n)) * Real.exp (q * n) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos (q * n)]
    have h8 : q * n * Real.exp (q * n) ≤ q * Real.exp (3 * n) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hq0.le
      calc
        _ ≤ Real.exp n * Real.exp n := mul_le_mul h4 (Real.exp_le_exp.mpr
          (mul_le_of_le_one_left hn hq1)) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp (2 * n) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [show 0 ≤ n from hn])
    exact ⟨by linarith,h7.trans h8⟩
  have hr (l : Ring I E) : κ₁ l ≤ ENNReal.ofReal q * κ₂ l := by
    simp only [κ₁, κ₂]
    rw [mul_left_comm, ← ENNReal.ofReal_mul hq0.le]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hs l).2)
  have hκ12 : κ₁ ≤ κ₂ := fun l => (hr l).trans
    ((mul_le_mul' (ENNReal.ofReal_le_one.mpr hq1) le_rfl).trans_eq (one_mul _))
  have hm : mark (N := N) a b c u v J h κ₁ ≤ ENNReal.ofReal q *
      mark a b c u v J h (fun l => plain u v J h l * ENNReal.ofReal (passes {e} l)) +
        ENNReal.ofReal (q ^ 2) * G := by
    have h2 : κ₁ ≤ (fun l => ENNReal.ofReal q * (plain u v J h l * ENNReal.ofReal (passes {e} l))) +
        fun l => ENNReal.ofReal (q ^ 2) * κ₂ l := by
      intro l
      simp only [κ₁, κ₂, Pi.add_apply]
      refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hs l).1)).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_add (mul_nonneg hq0.le (passes_nonneg _ _)) (by positivity),
        ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_mul (sq_nonneg q)]
      ring
    refine (mark_mono h2).trans ?_
    rw [mark_add, mark_const_mul, mark_const_mul]
    refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
    have h3 : plain u v J h + κ₂ ≤ plain u v J h + (κ₂ + κ₂) := fun l =>
      add_le_add le_rfl (le_add_of_nonneg_left zero_le)
    exact (le_add_of_nonneg_left zero_le).trans (add_mark_le hJ hh h3)
  have h3 := (hu q hq0.le hq1).1
  have h4 : ENNReal.ofReal (partition H + q * (partition H * mean H X)) ≤
      ENNReal.ofReal (partition fun σ => H σ + (Real.exp q - 1) * X σ) +
        ENNReal.ofReal (q ^ 2 * C) := by
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  refine h4.trans ?_
  rw [← h1, hκ]
  refine (add_le_add ((colour_le_mark hr hκ12).trans (add_le_add (add_le_add le_rfl hm) le_rfl))
    le_rfl).trans (le_of_eq ?_)
  rw [base_eq hab hac hbc hJ hh, ← ENNReal.ofReal_pow hq0.le, ENNReal.ofReal_mul (sq_nonneg q)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
