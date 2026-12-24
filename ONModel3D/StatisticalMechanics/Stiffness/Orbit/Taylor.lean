module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Regular
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Taylor's formula of second order for an energy along the orbits of a one-parameter
group, with a uniform bound of the third variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter
open scoped Topology

theorem abs_le_of_slope {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0) {M t : ℝ}
    (hM : ∀ s, |s| ≤ |t| → |f' s| ≤ M) : |f t| ≤ M * |t| := by
  have h1 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
    (f := f) (x := 0) (y := t) (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => hM s (abs_le.mpr hs)) ⟨by simp, by simp⟩ (abs_le.mp le_rfl)
  simpa [h0] using h1

/-- Taylor's formula of second order along the orbits. -/
theorem IsRegular.taylor {Ω : Type*} [TopologicalSpace Ω] {T : Turn Ω} {E X Y W : Ω → ℝ} {C D : ℝ}
    (h : IsRegular T E X Y W C) (hD : 0 ≤ D) (hW : ∀ σ, |W σ| ≤ D) (t : ℝ) (σ : Ω) :
    |E (T.move t σ) - E σ - t * X σ - t ^ 2 / 2 * Y σ| ≤ D * |t| ^ 3 := by
  have h1 (s : ℝ) : |Y (T.move s σ) - Y σ| ≤ D * |s| := h.third.abs_sub_le fun _ _ => hW _
  have h2 (s : ℝ) : |X (T.move s σ) - X σ - s * Y σ| ≤ D * |s| * |s| := by
    refine abs_le_of_slope (f := fun s => X (T.move s σ) - X σ - s * Y σ)
      (f' := fun s => Y (T.move s σ) - Y σ) (fun u => ?_) (by simp [T.move_zero]) fun u hu =>
        (h1 u).trans (mul_le_mul_of_nonneg_left hu hD)
    exact (((h.second.deriv u σ).sub_const (X σ)).sub ((hasDerivAt_id u).mul_const (Y σ))).congr_deriv
      (by ring)
  have h3 := abs_le_of_slope (f := fun s => E (T.move s σ) - E σ - s * X σ - s ^ 2 / 2 * Y σ)
    (f' := fun s => X (T.move s σ) - X σ - s * Y σ) (M := D * |t| * |t|) (t := t) (fun u => ?_)
    (by simp [T.move_zero]) fun u hu => (h2 u).trans (by gcongr)
  · refine h3.trans (le_of_eq (by ring))
  · have h4 := (((h.first.deriv u σ).sub_const (E σ)).sub ((hasDerivAt_id u).mul_const (X σ))).sub
      ((((hasDerivAt_id u).pow 2).div_const 2).mul_const (Y σ))
    refine h4.congr_deriv ?_
    simp only [id, Nat.cast_ofNat]
    ring

theorem tendsto_zero_of_le {ι : Type*} {l : Filter ι} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, f i ≤ ε) : Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 i)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
