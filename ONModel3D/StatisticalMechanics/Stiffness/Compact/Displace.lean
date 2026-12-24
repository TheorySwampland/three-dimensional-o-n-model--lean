module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Path
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Weight
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-! A random array with bounded moments and a weighted energy of the order of the
scale. Under a displacement of relative size a^8 its mean square on a box
changes at most by the order a^4, with a constant independent of the scale.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {C : ℝ} {R : ℕ}
  {V : Site → Ω → ℝ} {W : LatticeBond → Ω → ℝ}

/-- An array with bounded moments at the scale R whose squared slopes, divided by
weights with bounded moments, have total mean at most C R. -/
structure Smooth (μ : Measure Ω) (m : ℕ → ℝ) (C : ℝ) (R : ℕ) (V : Site → Ω → ℝ)
    (W : LatticeBond → Ω → ℝ) : Prop where
  field : ∀ x, Moderate μ m (V x)
  weight : ∀ e, Moderate μ m (W e)
  one_le : ∀ e, ∀ᵐ ω ∂μ, 1 ≤ W e ω
  slope : ∀ F : Finset LatticeBond,
    ∑ e ∈ F, ∫ ω, (V (target e) ω - V e.1 ω) ^ 2 / W e ω ∂μ ≤ C * R

namespace Smooth

theorem energy_nonneg (h : Smooth μ m C R V W) (hR : 1 ≤ R) : 0 ≤ C := by
  have h0 := h.slope ∅
  rw [Finset.sum_empty] at h0
  have : (0:ℝ) < R := by exact_mod_cast hR
  exact nonneg_of_mul_nonneg_left h0 this

theorem slope_le (h : Smooth μ m C R V W) (F : Finset LatticeBond) :
    ∑ e ∈ F, ∫ ω, |V (target e) ω - V e.1 ω| ∂μ ≤ √(C * R) * √(F.card * m 1) := by
  have hb := sum_integral_weight_le F (g := fun _ _ => 1)
    (fun e _ => (h.field (target e)).sub (h.field e.1))
    (fun e _ => (h.weight e).of_le aestronglyMeasurable_const (by
      filter_upwards [h.one_le e] with ω hω
      rw [abs_one]
      exact hω.trans (le_abs_self _)))
    (fun e _ => h.weight e) (fun e _ => h.one_le e) (h.slope F) (B := F.card * m 1) (by
      simp only [one_pow, mul_one]
      refine (Finset.sum_le_card_nsmul F _ (m 1) fun e _ => ?_).trans_eq (nsmul_eq_mul _ _)
      refine (integral_mono (h.weight e).integrable_one (h.weight e).integrable_one.abs
        fun ω => le_abs_self _).trans ?_
      simpa only [pow_one] using (h.weight e).le 1)
  simpa only [mul_one] using hb

/-- The third moment of an increment. -/
def cubic (m : ℕ → ℝ) : ℝ := 2 ^ 3 * (m 3 + m 3)

theorem shift_sq_le (h : Smooth μ m C R V W) (hR : 1 ≤ R) {a c : ℝ} (_ha : 0 ≤ a) (_hc : 0 ≤ c)
    {k : Site} (hk : ∀ i, |(k i : ℝ)| ≤ a ^ 8 * R) {Q : Finset Site} (hQ : (Q.card : ℝ) ≤ c * R ^ 3) :
    ∑ x ∈ Q, ∫ ω, (V (x + k) ω - V x ω) ^ 2 ∂μ ≤
      √(3 * √(C * (c * m 1)) * (c * cubic m)) * a ^ 4 * R ^ 3 := by
  have hC := h.energy_nonneg hR
  have hR0 : (0:ℝ) ≤ R := Nat.cast_nonneg R
  have m1 : 0 ≤ m 1 := (h.weight (0, 0)).nonneg 1
  have m3 : 0 ≤ m 3 := (h.weight (0, 0)).nonneg 3
  have h3 : 0 ≤ cubic m := by unfold cubic; positivity
  have hB (F : Finset LatticeBond) (hF : F.card ≤ Q.card) :
      ∑ e ∈ F, ∫ ω, |V (target e) ω - V e.1 ω| ∂μ ≤ √(C * (c * m 1)) * R ^ 2 := by
    refine (h.slope_le F).trans (sqrt_mul_sqrt_le (by positivity) (by positivity) ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (F.card : ℝ) ≤ c * R ^ 3 := (Nat.cast_le.mpr hF).trans hQ
    calc C * R * (F.card * m 1) ≤ C * R * (c * R ^ 3 * m 1) := by gcongr
      _ = _ := by ring
  have h1 := shift_le (fun x => (h.field x).integrable_one) hB k Q le_rfl
  have hs : ∑ i, |(k i : ℝ)| ≤ 3 * (a ^ 8 * R) :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => hk i).trans_eq (by simp)
  have h1' : ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ∂μ ≤
      3 * √(C * (c * m 1)) * a ^ 8 * R ^ 3 := by
    refine h1.trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq ?_)
    ring
  have h2 : ∑ x ∈ Q, ∫ ω, |V (x + k) ω - V x ω| ^ 3 ∂μ ≤ c * cubic m * R ^ 3 := by
    refine (Finset.sum_le_card_nsmul Q _ (cubic m) fun x _ =>
      ((h.field (x + k)).sub (h.field x)).le 3).trans ?_
    rw [nsmul_eq_mul]
    calc (Q.card : ℝ) * cubic m ≤ c * R ^ 3 * cubic m := by gcongr
      _ = _ := by ring
  refine (sum_integral_sq_le Q (fun x _ => (h.field (x + k)).sub (h.field x)) h1' h2).trans ?_
  refine sqrt_mul_sqrt_le (by positivity) (by positivity) (le_of_eq ?_)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

end Smooth

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
