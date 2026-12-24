module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Potential
import Mathlib.Tactic.FieldSimp

/-! Two integrations by parts in one projected spin, in place of the density
expansion of uniform-phase-diagram/center/smooth.md, lines 53–70. A regularized
inverse of the outside radius keeps every multiplier continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity

variable {I : Type*} [DecidableEq I] {N : ℕ+} {i j a : Fin N} {t : I} {k : I → Fin N → ℝ}
  {ε : ℝ}

/-- The regularized inverse of the squared outside radius. -/
def inverse (ε : ℝ) (i j : Fin N) (t : I) (σ : I → Spin N) : ℝ := (radius i j t σ + ε)⁻¹

/-- The regularized indicator of a positive outside radius. -/
def fraction (ε : ℝ) (i j : Fin N) (t : I) (σ : I → Spin N) : ℝ :=
  radius i j t σ * inverse ε i j t σ

/-- The multiplier after one integration by parts, without the inverse radii. -/
def first (ε : ℝ) (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  ((N : ℕ) - 4 * fraction ε i j t σ) * (σ t).val a - slope i j a k t σ

def second (ε : ℝ) (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  ((N : ℕ) - 4 * fraction ε i j t σ) * radius i j t σ +
    8 * (σ t).val a ^ 2 * fraction ε i j t σ * (1 - fraction ε i j t σ) - bend i j a k t σ

/-- The multiplier replacing two derivatives along the axis `a`. -/
def score (ε : ℝ) (i j a : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  inverse ε i j t σ ^ 2 *
    (((N : ℕ) - 2 - 4 * fraction ε i j t σ) * (σ t).val a * first ε i j a k t σ -
      second ε i j a k t σ - first ε i j a k t σ * slope i j a k t σ)

omit [DecidableEq I] in
theorem inverse_pos (hij : i ≠ j) (hε : 0 < ε) (σ : I → Spin N) : 0 < inverse ε i j t σ :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (radius_nonneg hij t σ) hε)

omit [DecidableEq I] in
theorem denom_ne (hij : i ≠ j) (hε : 0 < ε) (σ : I → Spin N) : radius i j t σ + ε ≠ 0 :=
  (add_pos_of_nonneg_of_pos (radius_nonneg hij t σ) hε).ne'

omit [DecidableEq I] in
theorem continuous_inverse (hij : i ≠ j) (hε : 0 < ε) : Continuous (inverse (I := I) ε i j t) :=
  ((continuous_radius i j t).add continuous_const).inv₀ (denom_ne hij hε)

omit [DecidableEq I] in
theorem continuous_fraction (hij : i ≠ j) (hε : 0 < ε) :
    Continuous (fraction (I := I) ε i j t) :=
  (continuous_radius i j t).mul (continuous_inverse hij hε)

omit [DecidableEq I] in
theorem fraction_mem (hij : i ≠ j) (hε : 0 < ε) (σ : I → Spin N) :
    0 ≤ fraction ε i j t σ ∧ fraction ε i j t σ ≤ 1 := by
  have hr := radius_nonneg hij t σ
  refine ⟨mul_nonneg hr (inverse_pos hij hε σ).le, ?_⟩
  exact (div_le_one (add_pos_of_nonneg_of_pos hr hε)).mpr (le_add_of_nonneg_right hε.le)

omit [DecidableEq I] in
theorem continuous_first (hij : i ≠ j) (hε : 0 < ε) (k : I → Fin N → ℝ) :
    Continuous (first ε i j a k t) :=
  ((continuous_const.sub (continuous_const.mul (continuous_fraction hij hε))).mul
    (continuous_coord t a)).sub (continuous_slope i j a k t)

omit [DecidableEq I] in
theorem continuous_second (hij : i ≠ j) (hε : 0 < ε) (k : I → Fin N → ℝ) :
    Continuous (second ε i j a k t) := by
  have hf := continuous_fraction (I := I) (t := t) hij hε
  have hr := continuous_radius (I := I) i j t
  have hu := continuous_coord (I := I) t a
  have hb := continuous_bend i j a k t
  unfold second
  fun_prop

omit [DecidableEq I] in
theorem continuous_score (hij : i ≠ j) (hε : 0 < ε) (k : I → Fin N → ℝ) :
    Continuous (score ε i j a k t) := by
  have hf := continuous_fraction (I := I) (t := t) hij hε
  have hv := continuous_inverse (I := I) (t := t) hij hε
  have hu := continuous_coord (I := I) t a
  have h1 := continuous_first (a := a) (t := t) hij hε k
  have h2 := continuous_second (a := a) (t := t) hij hε k
  have hs := continuous_slope i j a k t
  unfold score
  fun_prop

theorem lift_inverse (hij : i ≠ j) (ha : a = i ∨ a = j) (hε : 0 < ε) :
    Lift i j a t (inverse ε i j t)
      (fun σ => 2 * (σ t).val a * fraction ε i j t σ * inverse ε i j t σ) := by
  have hc : Continuous fun σ : I → Spin N => radius i j t σ + ε :=
    (continuous_radius i j t).add continuous_const
  have h := ((lift_radius (t := t) hij ha).add (Lift.const ε)).inv hc (denom_ne hij hε)
  exact h.congr fun σ => by
    simp only [fraction, inverse]
    ring

theorem lift_fraction (hij : i ≠ j) (ha : a = i ∨ a = j) (hε : 0 < ε) :
    Lift i j a t (fraction ε i j t)
      (fun σ => -2 * (σ t).val a * fraction ε i j t σ * (1 - fraction ε i j t σ)) := by
  have h := (lift_radius (t := t) hij ha).mul (continuous_radius i j t)
    (continuous_inverse hij hε) (lift_inverse hij ha hε)
  exact h.congr fun σ => by
    simp only [fraction]
    ring

theorem lift_first (hij : i ≠ j) (ha : a = i ∨ a = j) (hε : 0 < ε) :
    Lift i j a t (first ε i j a k t) (second ε i j a k t) := by
  have hf := (Lift.const ((N : ℕ) : ℝ)).sub ((lift_fraction (t := t) hij ha hε).const_mul 4)
  have hc : Continuous fun σ : I → Spin N => ((N : ℕ) : ℝ) - 4 * fraction ε i j t σ :=
    continuous_const.sub (continuous_const.mul (continuous_fraction hij hε))
  have h := (hf.mul hc (continuous_coord t a) (lift_self hij ha)).sub (lift_slope (k := k) hij ha)
  exact h.congr fun σ => by
    unfold second
    ring

variable [Fintype I] {F F₁ F₂ : (I → Spin N) → ℝ}

omit [DecidableEq I] in
theorem mean_transfer {H X Y P Q : (I → Spin N) → ℝ} {z : ℝ} (hH : Continuous H)
    (hX : Continuous X) (hY : Continuous Y) (hP : Continuous P) (hQ : Continuous Q)
    (h : mean H X = z * mean H Y) (he : ∀ σ, P σ - Q σ = X σ - z * Y σ) :
    mean H P = mean H Q := by
  have h1 := mean_sub H hP hQ hH
  have h2 := mean_sub H (G := fun σ => z * Y σ) hX (continuous_const.mul hY) hH
  rw [mean_const_mul] at h2
  simp only [he] at h1
  linarith only [h, h1, h2]

/-- Two horizontal derivatives are replaced by the score. -/
theorem mean_score (hij : i ≠ j) (ha : a = i ∨ a = j) (hε : 0 < ε)
    (hF : Continuous F) (h₁ : Continuous F₁) (h₂ : Continuous F₂)
    (hf : Lift i j a t F (fun σ => radius i j t σ * F₁ σ))
    (hf₁ : Lift i j a t F₁ (fun σ => radius i j t σ * F₂ σ)) :
    mean (potential k) (fun σ => fraction ε i j t σ ^ 2 * F₂ σ) =
      mean (potential k) (fun σ => F σ * score ε i j a k t σ) := by
  have hH := continuous_potential k
  have hW := lift_potential (t := t) (k := k) hij ha
  have hv := continuous_inverse (I := I) (t := t) hij hε
  have hr := continuous_fraction (I := I) (t := t) hij hε
  have hR := continuous_radius (I := I) i j t
  have hs := continuous_slope i j a k t
  have hq := continuous_first (a := a) (t := t) hij hε k
  have hq' := continuous_second (a := a) (t := t) hij hε k
  have hu := continuous_coord (I := I) t a
  have hi := lift_inverse (t := t) hij ha hε
  have hφ := lift_fraction (t := t) hij ha hε
  have hrv : Continuous fun σ => fraction ε i j t σ * inverse ε i j t σ := hr.mul hv
  have hvv : Continuous fun σ => inverse ε i j t σ * inverse ε i j t σ := hv.mul hv
  have hvq : Continuous fun σ => inverse ε i j t σ * inverse ε i j t σ * first ε i j a k t σ :=
    hvv.mul hq
  have h1 := mean_lift hij ha hH (h₁.mul hrv) hW (hf₁.mul h₁ hrv (hφ.mul hr hv hi))
  have h2 := mean_lift hij ha hH (hF.mul hvq) hW
    (hf.mul hF hvq ((hi.mul hv hv hi).mul hvv hq (lift_first (k := k) hij ha hε)))
  have he1 : mean (potential k) (fun σ => fraction ε i j t σ ^ 2 * F₂ σ) =
      mean (potential k) (fun σ => F₁ σ * (fraction ε i j t σ * inverse ε i j t σ) *
        first ε i j a k t σ) := by
    refine mean_transfer hH ?_ ?_ ?_ ?_ h1 fun σ => ?_
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · simp only [first, fraction, Pi.mul_apply]
      ring
  refine he1.trans (mean_transfer hH ?_ ?_ ?_ ?_ h2 fun σ => ?_)
  · fun_prop
  · fun_prop
  · fun_prop
  · exact hF.mul (continuous_score hij hε k)
  · simp only [score, fraction, Pi.mul_apply]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
