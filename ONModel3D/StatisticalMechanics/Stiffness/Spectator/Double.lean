module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Reverse
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Holder
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Profile

/-! Doubling the angle of the rotated plane raises the normalized integral with a
truncated square for the third colour to at least its fourth power, up to the
loss of angle paid by the plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J₀ J : E → ℝ} {h : I → ℝ} {t α : E → ℝ}

omit [DecidableEq I] in
theorem planePart_fourth (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (t : E → ℝ) (σ : I → Spin N) :
    planePart a b u v J h t σ ^ 4 ≤
      planePart a b u v J h (fun e => 2 * t e) σ * planePart a b u v J h 0 σ ^ 3 := by
  have hr : 0 ≤ localRatio a b u v J h t σ := zero_le_one.trans (one_le_localRatio hJ hh t σ)
  have h1 := ENNReal.ofReal_le_ofReal
    (localRatio_double (a := a) (b := b) (u := u) (v := v) hJ hh t σ)
  rw [ENNReal.ofReal_pow hr] at h1
  rw [planePart_eq t, planePart_eq (fun e => 2 * t e), planePart_zero, mul_pow]
  exact (mul_le_mul' h1 le_rfl).trans_eq (by ring)

theorem measurable_colour (ρ : Ring I E → ℝ≥0∞) : Measurable fun σ : I → Spin N =>
    ENNReal.ofReal (Real.exp (rest a b c u v J₀ σ)) *
      (gas u v ρ (axial (component c σ)) * planePart a b u v J h t σ) :=
  (continuous_rest.rexp).measurable.ennreal_ofReal.mul
    ((measurable_gas ρ).mul (measurable_planePart t))

/-- Hölder's inequality with the doubled angle and the doubled weight. -/
theorem colour_fourth (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) {ρ ρ₁ ρ₂ : Ring I E → ℝ≥0∞}
    (hρ : ∀ l, ρ l ^ 4 ≤ ρ₁ l * ρ₂ l ^ 3) :
    colour a b c u v J₀ J h t ρ ^ 4 ≤ colour a b c u v J₀ J h (fun e => 2 * t e) ρ₁ *
      colour a b c u v J₀ J h 0 ρ₂ ^ 3 := by
  refine lintegral_fourth _ (measurable_colour ρ₁).aemeasurable (measurable_colour ρ₂).aemeasurable
    fun σ => ?_
  have h1 : gas u v ρ (axial (component c σ)) ^ 4 ≤ gas u v ρ₁ (axial (component c σ)) *
      gas u v ρ₂ (axial (component c σ)) ^ 3 :=
    soup_fourth hρ (fun m => le_of_eq (by ring)) 0
  rw [mul_pow, mul_pow]
  exact (mul_le_mul' le_rfl (mul_le_mul' h1 (planePart_fourth hJ hh t σ))).trans_eq (by ring)

/-- The loops of the third colour without any additional factor. -/
def plain (u v : E → I) (J : E → ℝ) (h : I → ℝ) (l : Ring I E) : ℝ≥0∞ :=
  2⁻¹ * ringWeight u v (Sum.elim J h) 0 l

/-- The flow of a loop through a table on the edges. -/
def flux (α : E → ℝ) (l : Ring I E) : ℝ := ringSum (Sum.elim α 0) l

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem flux_smul (t : ℝ) (α : E → ℝ) (l : Ring I E) :
    flux (fun e => t * α e) l = t * flux α l := by
  rw [flux, flux, ringSum, ringSum, loopSum, loopSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases l.2 i with ⟨k,b⟩
  cases k <;> cases b <;> simp [orient]

/-- The loops of the third colour with the exponential of a truncated square. -/
def third (u v : E → I) (J : E → ℝ) (h : I → ℝ) (δ : ℝ) (α : E → ℝ) (l : Ring I E) : ℝ≥0∞ :=
  plain u v J h l * ENNReal.ofReal (bonus δ (flux α l))

/-- The integral with the additional weight of the third colour. -/
def bright (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (δ : ℝ) (α : E → ℝ) : ℝ≥0∞ :=
  colour a b c u v J J h α (third u v J h δ α)

/-- The integral without rotation. -/
def base (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) : ℝ≥0∞ :=
  colour a b c u v J J h 0 (plain u v J h)

omit [Fintype I] [Fintype E] [DecidableEq I] in
/-- The two colours on one loop. -/
theorem weight_add {x y : ℝ} (hy : 0 ≤ y) (J : E → ℝ) (h : I → ℝ) (l : Ring I E) :
    ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh x) +
      plain u v J h l * ENNReal.ofReal y =
        ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh x + 1/2 * y) := by
  rw [ENNReal.ofReal_add (Real.cosh_pos x).le (by positivity), ENNReal.ofReal_mul (by norm_num),
    one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, plain]
  ring

/-- One doubling. -/
theorem bright_double (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1/32) (α : E → ℝ) :
    bright a b c u v J h δ (fun e => (1 - loss δ) * α e) ^ 4 ≤
      bright a b c u v J h δ (fun e => 2 * α e) * base a b c u v J h ^ 3 := by
  let q (l : Ring I E) := bonus δ (2 * flux α l) ^ (1/4 : ℝ)
  let Q (l : Ring I E) : ℝ≥0∞ := plain u v J h l * ENNReal.ofReal (q l)
  have hq (l : Ring I E) : 0 ≤ q l := Real.rpow_nonneg (bonus_pos _ _).le _
  have h2 : bright a b c u v J h δ (fun e => (1 - loss δ) * α e) ≤
      colour a b c u v J J h α Q := by
    rw [bright, colour_gas hab hac hbc hJ hh, colour_gas hab hac hbc hJ hh, gas_even, gas_even]
    refine soup_mono (fun l => ?_) le_rfl 0
    have hw : ringSum (Sum.elim (fun e => (1 - loss δ) * α e) 0) l = (1 - loss δ) * flux α l :=
      flux_smul _ α l
    simp only [Pi.add_apply, evenWeight, hw]
    change _ ≤ ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l)) + _
    by_cases hl : ringVisits u v l none = 0
    · simp only [free, hl, ite_true, third, flux_smul, Q]
      rw [weight_add (bonus_pos _ _).le, weight_add (hq l)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (bonus_double h0 h1 _))
    · simp only [free, hl, ite_false, add_zero]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.cosh_le_cosh.mpr ?_))
      have hl0 := loss_pos δ
      have hl1 := loss_lt_half h0 h1
      rw [abs_mul, abs_of_pos (by linarith)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  refine (pow_le_pow_left' h2 4).trans (colour_fourth hJ hh fun l => le_of_eq ?_)
  have hp : ENNReal.ofReal (q l) ^ 4 = ENNReal.ofReal (bonus δ (2 * flux α l)) := by
    rw [← ENNReal.ofReal_pow (hq l), ← Real.rpow_natCast, ← Real.rpow_mul (bonus_pos _ _).le]
    norm_num
  simp only [Q, third, flux_smul]
  rw [mul_pow, hp]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
