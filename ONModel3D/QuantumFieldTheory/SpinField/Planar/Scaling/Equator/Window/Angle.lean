module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Transport
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fixed and moving angle estimates from a common differential inequality.
The second coordinate is the logarithm of the aperture. On the trip
between adjacent apertures the log-time advances by D while that
coordinate decreases by 16. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Filter Set

/-- For z = log η, the aperture here is η times the sixteenth power of
the relative arm length exp (−i). -/
def aperture (z : ℝ) (i : ℕ) : ℝ := z - 16 * i

def table (F : ℝ × ℝ → ℝ) (z : ℝ) (i : ℕ) (s : ℝ) : ℝ := F (s, aperture z i)

/-- At one point the angle derivative is nonnegative and the time
derivative controls it up to an additive loss. -/
structure Direction (F : ℝ × ℝ → ℝ) (c e s x : ℝ) : Prop where
  diff : DifferentiableAt ℝ F (s, x)
  angular : 0 ≤ fderiv ℝ F (s, x) (0, 1)
  lower : -e ≤ fderiv ℝ F (s, x) (1, 0) - c * fderiv ℝ F (s, x) (0, 1)

/-- The same loss estimate holds across one angular band after the
threshold for that band. -/
structure Angle (F : ℝ × ℝ → ℝ) (z c : ℝ) (T e : ℕ → ℝ) : Prop where
  threshold : Monotone T
  speed : 0 ≤ c
  control : ∀ᶠ i in atTop, ∀ s : ℝ, T i ≤ s →
    ∀ x ∈ Icc (aperture z (i+1)) (aperture z i), Direction F c (e i) s x

variable {F : ℝ × ℝ → ℝ} {z c s x D : ℝ} {T e : ℕ → ℝ}

theorem aperture_succ (z : ℝ) (i : ℕ) : aperture z (i+1) = aperture z i - 16 := by
  unfold aperture
  rw [Nat.cast_succ]
  ring

private theorem slope_of_deriv {f : ℝ → ℝ} {a b d : ℝ}
    (h : ∀ u ∈ Icc a b, ∃ r : ℝ, HasDerivAt f r u ∧ -d ≤ r) : Slope f a b d := by
  constructor
  · intro u hu
    obtain ⟨_, hr, _⟩ := h u hu
    exact hr.continuousAt.continuousWithinAt
  · intro u hu
    obtain ⟨_, hr, _⟩ := h u (Ioo_subset_Icc_self hu)
    exact hr.differentiableAt.differentiableWithinAt
  · intro u hu
    obtain ⟨_, hr, hle⟩ := h u (Ioo_subset_Icc_self hu)
    exact hle.trans_eq hr.deriv.symm

/-- The speed restriction can be imposed without dividing by D. -/
theorem Direction.move {d : ℝ} (h : Direction F c d s x)
    (hD : 0 ≤ D) (hc : 16 ≤ D * c) :
    -(D * d) ≤ fderiv ℝ F (s, x) (D, -16) := by
  have he : ((D, -16) : ℝ × ℝ) =
      D • ((1, 0) : ℝ × ℝ) - (16 : ℝ) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [he, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h.lower hD, mul_le_mul_of_nonneg_right hc h.angular]

/-- The two comparisons use only the rectangle swept by this step. -/
theorem band_step {d : ℝ}
    (h : ∀ r ∈ Icc s (s + D), ∀ y ∈ Icc (x - 16) x, Direction F c d r y)
    (hD : 0 ≤ D) (hc : 16 ≤ D * c) :
    F (s, x - 16) ≤ F (s, x) ∧ F (s, x) ≤ F (s + D, x - 16) + D * d := by
  constructor
  · have hle : x - 16 ≤ x := by linarith
    have hs : Slope (fun y => F (s, y)) (x - 16) x 0 := by
      apply slope_of_deriv
      intro y hy
      have hd := h s (left_mem_Icc.mpr (le_add_of_nonneg_right hD)) y hy
      refine ⟨_, hd.diff.hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y s).prodMk (hasDerivAt_id' y)), ?_⟩
      simpa only [neg_zero] using hd.angular
    have hl := hs.loss (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
    exact sub_nonpos.mp (by simpa only [zero_mul] using hl)
  · let path (v : ℝ) := (s + D * v, x - 16 * v)
    have hs : Slope (F ∘ path) 0 1 (D * d) := by
      apply slope_of_deriv
      intro v hv
      have hd := h (s + D * v)
        ⟨le_add_of_nonneg_right (mul_nonneg hD hv.1),
          add_le_add le_rfl (mul_le_of_le_one_right hD hv.2)⟩
        (x - 16 * v) ⟨by linarith only [hv.2], by linarith only [hv.1]⟩
      have hp : HasDerivAt path (D, -16) v := by
        simpa only [path, mul_one] using
          (((hasDerivAt_id' v).const_mul D).const_add s).prodMk
            (((hasDerivAt_id' v).const_mul 16).const_sub x)
      exact ⟨_, hd.diff.hasFDerivAt.comp_hasDerivAt v hp, hd.move hD hc⟩
    have hl := hs.loss (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simp only [Function.comp_apply, path, mul_zero, add_zero, sub_zero, mul_one] at hl
    linarith only [hl]

/-- The fixed-angle time derivative and the comparison with the next
table both follow from the bound on the same band. -/
theorem Angle.compare (h : Angle F z c T e) (he : Summable e) (hD : 0 ≤ D)
    (hc : 16 ≤ D * c) :
    Transport (table F z) T (fun i => D * e i) D ∧
    ∀ᶠ i in atTop, ∀ u v : ℝ, T i ≤ u → u ≤ v → Slope (table F z i) u v (e i) := by
  refine ⟨⟨h.threshold, hD, he.mul_left D, ?_⟩, ?_⟩
  · filter_upwards [h.control] with i hi s hs
    rw [aperture_succ] at hi
    unfold table
    rw [aperture_succ]
    exact band_step (fun r hr => hi r (hs.trans hr.1)) hD hc
  · filter_upwards [h.control] with i hi u v hu _hv
    apply slope_of_deriv
    intro t ht
    have ha : aperture z (i+1) ≤ aperture z i := by rw [aperture_succ]; linarith
    have hd := hi t (hu.trans ht.1) _ (right_mem_Icc.mpr ha)
    refine ⟨_, hd.diff.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (aperture z i))), ?_⟩
    exact hd.lower.trans (sub_le_self _ (mul_nonneg h.speed hd.angular))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
end
