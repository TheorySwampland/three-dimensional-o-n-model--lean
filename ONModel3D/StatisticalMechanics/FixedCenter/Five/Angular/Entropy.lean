module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular.Test

/-! The relative entropy of the fixed-table arrow law with respect to the
ordinary one is bounded by the gain at twice the shift. Zero-probability
arrows are allowed on both sides, including on the coordinate faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular

open Moderate.Exchange (tableGain tableRatio one_le_tableRatio tableGain_nonneg)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

theorem mass_exp (h : Network u v J D) (t : E → ℝ) (w : V → ℝ) (m : Flow E) :
    mass u v J t w m =
      mass u v J 0 w m * Real.exp (current t m - tableGain u v J t w) := by
  rw [mass_tilt, tableGain, Real.exp_sub, Real.exp_log
    (zero_lt_one.trans_le (one_le_tableRatio h.strength t w)), mul_div_assoc]

private theorem log_ratio_test {p r a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) :
    let q := p * Real.exp (r - a)
    q - p ≤ q * Real.log (q / p) ∧
      q * Real.log (q / p) ≤ p * Real.exp (2 * r - b) - q + q * b := by
  rcases hp.eq_or_lt with he | hp
  · subst p
    simp
  let q := p * Real.exp (r - a)
  have hq : 0 ≤ q := mul_nonneg hp.le (Real.exp_pos _).le
  have hl : Real.log (q / p) = r - a := by
    rw [show q = p * Real.exp (r - a) from rfl, mul_div_cancel_left₀ _ hp.ne', Real.log_exp]
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(r-a))) hq
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r+a-b)) hq
  have h3 : q * Real.exp (-(r-a)) = p := by
    unfold q
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have h4 : q * Real.exp (r+a-b) = p * Real.exp (2*r-b) := by
    unfold q
    rw [mul_assoc, ← Real.exp_add, show r - a + (r + a - b) = 2*r-b by ring]
  rw [h3] at h1
  rw [h4] at h2
  change q - p ≤ q * Real.log (q / p) ∧ q * Real.log (q / p) ≤ _ - q + q * b
  rw [hl]
  constructor
  · linarith only [h1]
  · linarith only [h2, mul_nonneg hq ha]

/-- Absolute summability and the relative entropy estimate. -/
theorem entropy_bound (h : Network u v J D) (t : E → ℝ) (hw : 0 ≤ w) :
    let L := fun m => mass u v J t w m * Real.log (mass u v J t w m / mass u v J 0 w m)
    Summable L ∧ 0 ≤ ∑' m, L m ∧ ∑' m, L m ≤ tableGain u v J (fun e => 2 * t e) w := by
  let L := fun m => mass u v J t w m * Real.log (mass u v J t w m / mass u v J 0 w m)
  let s := fun e => 2 * t e
  let b := tableGain u v J s w
  have hb : 0 ≤ b := tableGain_nonneg h.strength _ _
  have ht (m) : mass u v J t w m - mass u v J 0 w m ≤ L m ∧
      L m ≤ mass u v J s w m - mass u v J t w m + mass u v J t w m * b := by
    unfold L
    rw [mass_exp h t w m, mass_exp h s w m, current_double]
    exact log_ratio_test (mass_nonneg h 0 hw m) (tableGain_nonneg h.strength t w)
  have h₀ := hasSum_mass h 0 hw
  have h₁ := hasSum_mass h t hw
  have h₂ := hasSum_mass h s hw
  have hs : Summable L := by
    refine (h₀.add (h₂.add (h₁.mul_right b))).summable.of_norm_bounded fun m => ?_
    rw [Real.norm_eq_abs, abs_le]
    have hn := mass_nonneg h 0 hw m
    have hm := mass_nonneg h t hw m
    have hp := mass_nonneg h s hw m
    constructor <;> linarith only [(ht m).1, (ht m).2, hn, hm, hp, mul_nonneg hm hb]
  refine ⟨hs, ?_, ?_⟩
  · simpa only [sub_self] using hasSum_le (fun m => (ht m).1) (h₁.sub h₀) hs.hasSum
  · simpa only [sub_self, one_mul, zero_add, b, s] using
      hasSum_le (fun m => (ht m).2) hs.hasSum ((h₂.sub h₁).add (h₁.mul_right b))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Angular
end
