module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Restriction to a smaller report, perturbation by old observations
and a test of a clipped coordinate in the square-root metric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [CompactSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [CompactSpace Y] {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {k r k' : X → ℝ} {s t : Y → ℝ}

private theorem int {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private def slope (x y : ℝ) := 1 - Real.sqrt y / Real.sqrt x

private theorem support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    slope x y * a + slope y x * b ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := by
  have hx' := Real.sqrt_pos.mpr hx
  have hy' := Real.sqrt_pos.mpr hy
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  unfold slope
  field_simp
  have h := sq_nonneg (Real.sqrt a * Real.sqrt y - Real.sqrt b * Real.sqrt x)
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
  linarith only [h]

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 = slope x y * x + slope y x * y := by
  have h (u v : ℝ) (hu : 0 < u) : slope u v * u = u - Real.sqrt v * Real.sqrt u := by
    rw [slope, sub_mul, one_mul]
    congr 1
    calc
      _ = Real.sqrt v / Real.sqrt u * (Real.sqrt u * Real.sqrt u) := by
        rw [← sq, Real.sq_sqrt hu.le]
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hu).ne']
  rw [h _ _ hx, h _ _ hy, sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]
  ring

/-- Pushing both densities through the same window restriction contracts
the loss. The proof tests the two marginals with the two tangent coefficients. -/
theorem loss_project {p : X → Y} (hp : Continuous p) (hk : Continuous k) (hr : Continuous r)
    (hK : ∀ x, 0 ≤ k x) (hR : ∀ x, 0 ≤ r x) (hs : Continuous s) (ht : Continuous t)
    (hS : ∀ y, 0 < s y) (hT : ∀ y, 0 < t y)
    (hpk : ∀ F : Y → ℝ, Continuous F →
      (∫ y, F y * s y ∂ν) = ∫ x, F (p x) * k x ∂μ)
    (hpr : ∀ F : Y → ℝ, Continuous F →
      (∫ y, F y * t y ∂ν) = ∫ x, F (p x) * r x ∂μ) :
    loss ν s t ≤ loss μ k r := by
  let f (y : Y) := slope (s y) (t y)
  let g (y : Y) := slope (t y) (s y)
  have hf : Continuous f := continuous_const.sub (ht.sqrt.div hs.sqrt fun y =>
    (Real.sqrt_pos.mpr (hS y)).ne')
  have hg : Continuous g := continuous_const.sub (hs.sqrt.div ht.sqrt fun y =>
    (Real.sqrt_pos.mpr (hT y)).ne')
  have e : loss ν s t = ∫ y, f y * s y + g y * t y ∂ν :=
    integral_congr_ae (ae_of_all _ fun y => tangent (hS y) (hT y))
  have hi := int (μ := μ) ((hf.comp hp).mul hk)
  have hj := int (μ := μ) ((hg.comp hp).mul hr)
  erw [e, integral_add (int (hf.mul hs)) (int (hg.mul ht)), hpk f hf, hpr g hg,
    ← integral_add hi hj]
  exact integral_mono (hi.add hj) (int ((hk.sqrt.sub hr.sqrt).pow 2))
    fun x => support (hS (p x)) (hT (p x)) (hK x) (hR x)

private theorem rooted {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  rcases le_total a b with h | h
  · have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg a)
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [he, Real.sq_sqrt ha, Real.sq_sqrt hb]
  · have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg b)
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [he, Real.sq_sqrt ha, Real.sq_sqrt hb]

/-- The posterior variation is paid only on the actual density. -/
theorem loss_change (μ : Measure X) [IsFiniteMeasure μ]
    (hk : Continuous k) (hr : Continuous r) (hk' : Continuous k')
    (hK : ∀ x, 0 ≤ k x) (hK' : ∀ x, 0 ≤ k' x) :
    loss μ k' r ≤ 2 * ((∫ x, |k' x - k x| ∂μ) + loss μ k r) := by
  unfold loss
  erw [← integral_add (int (hk'.sub hk).abs) (int ((hk.sqrt.sub hr.sqrt).pow 2)),
    ← integral_const_mul]
  apply integral_mono (int ((hk'.sqrt.sub hr.sqrt).pow 2))
    (int (continuous_const.mul ((hk'.sub hk).abs.add ((hk.sqrt.sub hr.sqrt).pow 2))))
  intro x
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  nlinarith only [rooted (hK' x) (hK x),
    sq_nonneg (Real.sqrt (k' x) - 2 * Real.sqrt (k x) + Real.sqrt (r x))]

/-- Each clipped coordinate has absolute value at most a quarter.
Its mean error is at most half the square root of the full window loss. -/
theorem loss_test (hk : Continuous k) (hr : Continuous r)
    (hK : ∀ x, 0 ≤ k x) (hR : ∀ x, 0 ≤ r x)
    (mk : (∫ x, k x ∂μ) = 1) (mr : (∫ x, r x ∂μ) = 1)
    {f : X → ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1 / 4) :
    |(∫ x, f x * k x ∂μ) - ∫ x, f x * r x ∂μ| ≤ Real.sqrt (loss μ k r) / 2 := by
  let d (x : X) := Real.sqrt (k x) - Real.sqrt (r x)
  let u (x : X) := f x * (Real.sqrt (k x) + Real.sqrt (r x))
  have cd : Continuous d := hk.sqrt.sub hr.sqrt
  have cu : Continuous u := hf.mul (hk.sqrt.add hr.sqrt)
  have hu : (∫ x, u x ^ 2 ∂μ) ≤ (1 / 2) ^ 2 := by
    have he : (∫ x, (k x + r x) / 8 ∂μ) = (1 / 2) ^ 2 := by
      rw [integral_div, integral_add (int hk) (int hr), mk, mr]
      norm_num
    refine (integral_mono (int (cu.pow 2)) (int ((hk.add hr).div_const _)) ?_).trans_eq he
    intro x
    simp only [u, Pi.pow_apply, Pi.add_apply]
    rw [mul_pow]
    have hx := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [sq_abs] at hx
    refine (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans ?_
    nlinarith only [Real.sq_sqrt (hK x), Real.sq_sqrt (hR x),
      sq_nonneg (Real.sqrt (k x) - Real.sqrt (r x))]
  erw [← integral_sub (int (hf.mul hk)) (int (hf.mul hr))]
  have e : (fun x => f x * k x - f x * r x) = fun x => d x * u x := by
    funext x
    dsimp only [d, u]
    rw [show ∀ a b c : ℝ, (a - b) * (c * (a + b)) = c * a ^ 2 - c * b ^ 2
        from by intros; ring, Real.sq_sqrt (hK x), Real.sq_sqrt (hR x)]
  erw [e]
  refine (OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := d) (g := u) (ρ := μ)
    (int (cd.pow 2)) (int (cu.pow 2))).trans ?_
  change Real.sqrt (loss μ k r) * _ ≤ _
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hu).trans_eq
    (Real.sqrt_sq (by norm_num))) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
