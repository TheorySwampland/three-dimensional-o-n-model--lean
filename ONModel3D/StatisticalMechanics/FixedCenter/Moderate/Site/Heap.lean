module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Pendant
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Bounds of the averaged one-site weight, moderate.md, section 4. The part which is odd
in the coordinate along the field is comparable to the square of this coordinate times
the mean of the neighbour plus the field. The constants are absolute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open Large.Sign (flip unit unit_eq isometry flip_hidden)
open scoped InnerProductSpace

section Real

theorem product_le_one {x y : ℝ} (hx : x ≤ 1) (h0 : 0 ≤ y) (hy : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_of_le_one_left h0 hx).trans hy

theorem cosh_le_exp_one {z : ℝ} (hz : |z| ≤ 1) : Real.cosh z ≤ Real.exp 1 := by
  rw [Real.cosh_eq]
  have h := abs_le.mp hz
  have h1 := Real.exp_le_exp.mpr h.2
  have h2 := Real.exp_le_exp.mpr (by linarith only [h.1] : -z ≤ 1)
  linarith only [h1, h2]

theorem sinh_sandwich {x y : ℝ} (hy : 0 ≤ y) (h1 : y ≤ 1) (hx : |x| ≤ 1) :
    y * x ^ 2 ≤ x * Real.sinh (y * x) ∧ x * Real.sinh (y * x) ≤ Real.exp 1 * (y * x ^ 2) := by
  have he : x * Real.sinh (y * x) = |x| * Real.sinh (y * |x|) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [mul_neg, Real.sinh_neg]
    ring
  have h0 : 0 ≤ y * |x| := mul_nonneg hy (abs_nonneg x)
  have h2 : |(y * |x|)| ≤ 1 := by
    rw [abs_of_nonneg h0]
    exact product_le_one h1 (abs_nonneg x) hx
  have h3 := Real.self_le_sinh_iff.mpr h0
  have h4 := (Large.Sign.sinh_le _ h0).trans (mul_le_mul_of_nonneg_left (cosh_le_exp_one h2) h0)
  rw [he, ← sq_abs x]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h3 (abs_nonneg x)]
  · nlinarith only [mul_le_mul_of_nonneg_left h4 (abs_nonneg x)]

end Real

section Spin

variable {N : ℕ+} {a b : Fin N}

/-- Change the sign of the coordinate `a`. -/
def reflect (a : Fin N) : Spin N ≃ₜ Spin N := rotateSpin (isometry a (-1))

theorem reflect_self (t : Spin N) : (reflect a t).val a = -t.val a := by
  change isometry a (-1) t.val a = _
  simp [Large.Sign.isometry_apply, unit]

theorem reflect_other (t : Spin N) {k : Fin N} (hk : k ≠ a) :
    (reflect a t).val k = t.val k := by
  change isometry a (-1) t.val k = _
  simp [Large.Sign.isometry_apply, hk]

theorem inner_rotate (u : ℤˣ) (r t : Spin N) :
    ⟪(rotateSpin (isometry a u) r).val, t.val⟫_ℝ =
      ⟪r.val, t.val⟫_ℝ - r.val a * t.val a + unit u * (r.val a * t.val a) := by
  have hk (k : Fin N) : (rotateSpin (isometry a u) r).val k =
      if k = a then unit u * r.val k else r.val k := Large.Sign.isometry_apply u r.val k
  have hi (y z : SpinSpace N) : ⟪y, z⟫_ℝ = ∑ k, y k * z k := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hi, hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase
    Finset.univ (fun k => r.val k * t.val k) (Finset.mem_univ a),
    Finset.sum_congr rfl fun k hk' => by rw [hk, ite_eq_right (Finset.ne_of_mem_erase hk')], hk]
  simp only [ite_true]
  ring

theorem abs_spin_le (t : Spin N) (k : Fin N) : |t.val k| ≤ 1 := by
  have h := PiLp.norm_apply_le t.val k
  rwa [norm_eq_of_mem_sphere t, Real.norm_eq_abs] at h

theorem planar_bounds (hab : a ≠ b) (t : Spin N) : 0 ≤ planar a b t ∧ planar a b t ≤ 1 := by
  have h := Large.Plane.radius_sq hab t
  have h1 := Large.Plane.radius_le_one (a := a) (b := b) t
  have h0 := Large.Plane.radius_nonneg (a := a) (b := b) t
  rw [planar, ← h]
  exact ⟨sq_nonneg _, pow_le_one₀ h0 h1⟩

/-- The part of the one-site energy which does not see the sign. -/
def cross (a b : Fin N) (s : ℝ) (r t : Spin N) : ℝ :=
  ⟪r.val, t.val⟫_ℝ - r.val a * t.val a + s * planar a b t

theorem tilt_eq (s h : ℝ) (r t : Spin N) :
    tilt a b s h r t = cross a b s r t + (r.val a * t.val a + h * t.val a) := by
  rw [tilt, cross]
  ring

theorem tilt_reflect (hab : a ≠ b) (s h : ℝ) (r t : Spin N) : tilt a b s h r (reflect a t) =
    cross a b s r t - (r.val a * t.val a + h * t.val a) := by
  have h1 := inner_rotate (a := a) (-1) t r
  have h2 : ⟪r.val, (reflect a t).val⟫_ℝ = ⟪r.val, t.val⟫_ℝ - 2 * (r.val a * t.val a) := by
    rw [real_inner_comm, real_inner_comm t.val r.val]
    refine h1.trans ?_
    simp only [unit, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  rw [tilt, cross, h2, planar, planar, reflect_self, reflect_other _ hab.symm]
  ring

theorem inner_bounds (r t : Spin N) : -1 ≤ ⟪r.val, t.val⟫_ℝ ∧ ⟪r.val, t.val⟫_ℝ ≤ 1 := by
  have h := abs_real_inner_le_norm r.val t.val
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul] at h
  exact abs_le.mp h

theorem mul_bounds {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : -1 ≤ x * y ∧ x * y ≤ 1 :=
  abs_le.mp ((abs_mul x y).trans_le (product_le_one hx (abs_nonneg y) hy))

theorem cross_bounds (hab : a ≠ b) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (r t : Spin N) :
    -2 ≤ cross a b s r t ∧ cross a b s r t ≤ 3 := by
  have h1 := inner_bounds r t
  have h2 := mul_bounds (abs_spin_le r a) (abs_spin_le t a)
  have h3 := planar_bounds hab t
  have h4 := mul_nonneg hs h3.1
  have h5 := product_le_one hs1 h3.1 h3.2
  rw [cross]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h4, h5]

theorem tilt_bounds (hab : a ≠ b) {s h : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (r t : Spin N) : -2 ≤ tilt a b s h r t ∧ tilt a b s h r t ≤ 3 := by
  have h1 := inner_bounds r t
  have h2 := mul_bounds ((abs_of_nonneg hh).trans_le hh1) (abs_spin_le t a)
  have h3 := planar_bounds hab t
  have h4 := mul_nonneg hs h3.1
  have h5 := product_le_one hs1 h3.1 h3.2
  rw [tilt]
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h4, h5]

/-- The odd part of the one-site weight. -/
theorem exp_sub_reflect (hab : a ≠ b) (s h : ℝ) (r t : Spin N) :
    t.val a * ((Real.exp (tilt a b s h r t) - Real.exp (tilt a b s h r (reflect a t))) / 2) =
      Real.exp (cross a b s r t) * (Real.cosh (h * t.val a) *
          (t.val a * Real.sinh (r.val a * t.val a))) +
        Real.exp (cross a b s r t) * (Real.cosh (r.val a * t.val a) *
          (t.val a * Real.sinh (h * t.val a))) := by
  have h1 := Real.sinh_add (r.val a * t.val a) (h * t.val a)
  have h2 := Real.sinh_eq (r.val a * t.val a + h * t.val a)
  have h3 := Real.exp_add (cross a b s r t) (r.val a * t.val a + h * t.val a)
  have h4 := Real.exp_add (cross a b s r t) (-(r.val a * t.val a + h * t.val a))
  rw [← sub_eq_add_neg] at h4
  rw [tilt_eq, tilt_reflect hab, h3, h4]
  linear_combination (-Real.exp (cross a b s r t) * t.val a) * h2 +
    (Real.exp (cross a b s r t) * t.val a) * h1

end Spin

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
