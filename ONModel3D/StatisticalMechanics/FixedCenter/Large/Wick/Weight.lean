module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Reading
import Mathlib.Tactic

/-! The normalized two-point and four-leg weights and the derivative of an open
path in the amplitude of its first site, uniform-phase-diagram/center/sign.md,
lines 36–47 and 58–74. In the variable `t = r²` the equation for the reading
`r * flux` is `2 ∂ₜ flux = source / r`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set

variable {V : Type*} [DecidableEq V]

/-- The part of a visit which remains after division by the amplitude. -/
def flux (i : V) (f : (V → ℝ) → ℝ) (r : V → ℝ) : ℝ := ∫ t in (0:ℝ)..r i, f (update r i t)

theorem sweep_eq_flux (i : V) (f : (V → ℝ) → ℝ) (r : V → ℝ) : sweep i f r = r i * flux i f r := rfl

theorem continuous_flux (i : V) {f : (V → ℝ) → ℝ} (hf : Continuous f) : Continuous (flux i f) := by
  have h : Continuous (uncurry fun (r : V → ℝ) (t : ℝ) => f (update r i t)) :=
    hf.comp (continuous_fst.update i continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h (continuous_apply i)

theorem hasDerivAt_flux (i : V) {f : (V → ℝ) → ℝ} (hf : Continuous f) (r : V → ℝ) (t : ℝ) :
    HasDerivAt (fun t => flux i f (update r i t)) (f (update r i t)) t := by
  have h : (fun t => flux i f (update r i t)) = fun t => ∫ s in (0:ℝ)..t, f (update r i s) := by
    funext t
    simp only [flux, update_self, update_idem]
  rw [h]
  have hc : Continuous fun s : ℝ => f (update r i s) := hf.comp (continuous_line i r)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

variable [Fintype V] {J : V → V → ℝ}

theorem kernel_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (r : V → ℝ) (i j : V) :
    0 ≤ kernel J r i j := div_nonneg (pair_nonneg hJ hJ0 i j r) (partition_pos r).le

theorem kernel_comm (r : V → ℝ) (i j : V) : kernel J r i j = kernel J r j i := by
  rw [kernel, kernel, pair_comm]

theorem kernel_self (r : V → ℝ) (i : V) : kernel J r i i = r i ^ 2 := by
  have h : pair J i i r = r i ^ 2 * partition J r := by
    rw [partition, ← average_const_mul]
    simp only [pair, average]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : signed s r i * signed s r i = r i ^ 2 := by
      change ((s i : ℤ) : ℝ) * r i * (((s i : ℤ) : ℝ) * r i) = _
      calc _ = ((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ) * r i ^ 2 := by ring
        _ = _ := by rw [sq_sign, one_mul]
    rw [h1, mul_one]
  rw [kernel, h, mul_div_cancel_right₀ _ (partition_pos r).ne']

theorem cross_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (r : V → ℝ)
    (i k j l : V) : 0 ≤ cross J r i k j l :=
  div_nonneg (four_nonneg hJ hJ0 i k j l r) (partition_pos r).le

theorem cross_swap (hJ : ∀ x y, J x y = J y x) (r : V → ℝ) (i k j l : V) :
    cross J r i k j l = cross J r j l i k := by
  rw [cross, cross, four_swap hJ]

theorem split_comm (hJ : ∀ x y, J x y = J y x) (a r : V → ℝ) (i j : V) :
    split J a r i j = split J a r j i := by
  rw [split, split, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [cross_swap hJ, mul_comm (a l)]

theorem magnet_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {a : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) (r : V → ℝ) (i : V) : 0 ≤ magnet J a r i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (kernel_nonneg hJ hJ0 r i k)

/-- The first inequality of sign.md (3). -/
theorem split_nonneg (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {a : V → ℝ}
    (ha : ∀ x, 0 ≤ a x) (r : V → ℝ) (i j : V) : 0 ≤ split J a r i j :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (ha k) (ha l)) (cross_nonneg hJ hJ0 r i k j l)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
