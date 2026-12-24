module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Window
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The derivatives of the logarithm of the conditional density of the quadrant
angles, continuity/scalar-variance/field.md (5). The first derivative in the
angle at `x` is `drift`, whose derivative in the angle at `y` is `curvature`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude swirl swirlAt)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {A : Finset Site} {η : SpinConfiguration N}
  {t : ↥A → ℝ}

/-- Changing one angle of the window turns one spin. -/
theorem place_update (E : Axes N) (t : ↥A → ℝ) (x : ↥A) (θ : ℝ) (η : SpinConfiguration N) :
    place E (Function.update t x (t x + θ)) η = swirlAt E x.val θ (place E t η) := by
  funext y
  by_cases hy : y = x.val
  · subst hy
    have h1 : place E t η x.val = E.point (η x.val) (t x) := place_in x.property
    have h2 : place E (Function.update t x (t x + θ)) η x.val = E.point (η x.val) (t x + θ) :=
      (place_in x.property).trans (congrArg _ (Function.update_self x _ t))
    have h3 (w : Spin N) : E.base (swirl E θ w).val = E.base w.val := E.base_join _ _ _
    rw [swirlAt, Function.update_self, h1, h2]
    refine E.ext_spin ?_ ?_ ?_
    · rw [h3, base_point, base_point]
    · rw [p_swirl, p_point, p_point, q_point, Real.cos_add]
      ring
    · rw [q_swirl, q_point, p_point, q_point, Real.sin_add]
      ring
  · rw [swirlAt, Function.update_of_ne hy]
    by_cases hA : y ∈ A
    · rw [place_in hA, place_in hA, Function.update_of_ne fun h => hy (congrArg Subtype.val h)]
    · rw [place_out hA, place_out hA]

theorem tension_window (β s : ℝ) (a : Site → ℝ) (x : ↥A) (ω : Site → Bool) :
    tension β s (some A) a x.val ω = tension β s none a x.val ω := by
  simp only [tension, (free_some A x.val).mpr x.property, free_none, true_or, ite_true]

/-- The energy of the window changes at the rate of the score. -/
theorem hasDerivAt_windowEnergy (x : ↥A) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) (p : Tables) :
    HasDerivAt (fun θ => windowEnergy β s E A (swirlAt E x.val θ η) p)
      (score β s E none x.val η p) 0 := by
  have ha : amplitude E.p η x = ⟪E.p, (η x).val⟫_ℝ := abs_of_pos hp
  have hb : amplitude E.q η x = ⟪E.q, (η x).val⟫_ℝ := abs_of_pos hq
  simp only [windowEnergy, amplitude_swirlAt, energy_update, tension_window]
  have h1 := ((((hasDerivAt_p_swirl E (η x) hp).sub_const (amplitude E.p η x)).mul_const
    (tension β s none (amplitude E.p η) x p.1)).const_add (Frozen.energy A
      (Frozen.bond β (amplitude E.p η)) (Frozen.site s (amplitude E.p η)) p.1)).fun_add
    ((((hasDerivAt_q_swirl E (η x) hq).sub_const (amplitude E.q η x)).mul_const
      (tension β s none (amplitude E.q η) x p.2)).const_add (Frozen.energy A
        (Frozen.bond β (amplitude E.q η)) (Frozen.site s (amplitude E.q η)) p.2))
  refine h1.congr_deriv ?_
  rw [score, ha, hb]
  ring

/-- The first derivative of the logarithm of the density of the angles. -/
theorem hasDerivAt_log_density (hβ : 0 ≤ β) (t : ↥A → ℝ) (x : ↥A)
    (hp : 0 < ⟪E.p, (place E t η x).val⟫_ℝ) (hq : 0 < ⟪E.q, (place E t η x).val⟫_ℝ) :
    HasDerivAt (fun θ => Real.log (angleDensity β s E none η (Function.update t x (t x + θ))))
      (drift β s E none x.val (place E t η)) 0 := by
  let ζ := place E t η
  have h1 (θ : ℝ) : angleDensity β s E none η (Function.update t x (t x + θ)) =
      angleDensity β s E none η t *
        ∫ p, Real.exp (shift β s E (Function.update t x (t x + θ)) ζ p) ∂pairLaw β s E none ζ := by
    have h := angleDensity_place (s := s) (E := E) (η := η) (v := none) hβ (by simp) t
      (Function.update t x (t x + θ))
    rw [eq_div_iff (angleDensity_pos β s E none η t).ne'] at h
    rw [← h, mul_comm]
    rfl
  have hz (p : Tables) : shift β s E (Function.update t x (t x + 0)) ζ p = 0 := by
    rw [shift, place_place, place_update, swirlAt_zero, sub_self]
  have hd (p : Tables) : HasDerivAt
      (fun θ => Real.exp (shift β s E (Function.update t x (t x + θ)) ζ p))
        (score β s E none x.val ζ p) 0 := by
    have h := ((hasDerivAt_windowEnergy (β := β) (s := s) x hp hq p).sub_const
      (windowEnergy β s E A ζ p)).exp
    have he : (fun θ => Real.exp (shift β s E (Function.update t x (t x + θ)) ζ p)) = fun θ =>
        Real.exp (windowEnergy β s E A (swirlAt E x.val θ ζ) p - windowEnergy β s E A ζ p) :=
      funext fun θ => by rw [shift, place_place, place_update]
    rw [he]
    refine h.congr_deriv ?_
    rw [swirlAt_zero, sub_self, Real.exp_zero, one_mul]
  have hI := hasDerivAt_integral (pairLaw β s E none ζ)
    (fun θ => (reads_shift β s E (Function.update t x (t x + θ)) ζ).comp Real.exp) hd
  have hI0 : ∫ p, Real.exp (shift β s E (Function.update t x (t x + 0)) ζ p)
      ∂pairLaw β s E none ζ = 1 := by
    simp only [hz, Real.exp_zero, integral_const, probReal_univ, one_smul]
  have hD := (angleDensity_pos β s E none η t).ne'
  simp only [h1]
  refine ((hI.const_mul (angleDensity β s E none η t)).log ?_).congr_deriv ?_
  · rw [hI0, mul_one]
    exact hD
  · rw [hI0, mul_one, mul_div_cancel_left₀ _ hD]
    rfl

/-- The second derivatives of the logarithm of the density of the angles. -/
theorem hasDerivAt_drift_angle (hβ : 0 ≤ β) (t : ↥A → ℝ) (x : Site) (y : ↥A)
    (hp : 0 < ⟪E.p, (place E t η y).val⟫_ℝ) (hq : 0 < ⟪E.q, (place E t η y).val⟫_ℝ) :
    HasDerivAt (fun θ => drift β s E none x (place E (Function.update t y (t y + θ)) η))
      (curvature β s E none x y.val (place E t η)) 0 := by
  simp only [place_update]
  exact hasDerivAt_drift hβ none x hp hq

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
