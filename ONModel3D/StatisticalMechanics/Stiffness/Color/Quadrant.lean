module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Equation
public import ONModel3D.StatisticalMechanics.Stiffness.Color.Empty
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Quadrant derivatives of functions of one colour. Turning a spin of the
environment changes the two amplitudes at its site with the velocities -b and a.
In these coordinates the potential of the first colour satisfies B u = v η / R²
in the classical sense at every inner angle, continuity/scalar-variance/potential.md
(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Function MeasureTheory
open Directional (adjacent)
open Mark (Axes)
open scoped InnerProductSpace

variable {N : ℕ+} {β s R d : ℝ} {E : Axes N} {Q : Finset Site} {g : Site → ℝ} {x y : Site}
  {η : SpinConfiguration N} {Φ : (Site → ℝ) → ℝ}

/-- The chain rule for the first amplitude. -/
theorem hasDerivAt_first (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (h : HasDerivAt (fun t => Φ (update (amplitude E.p η) x t)) d (amplitude E.p η x)) :
    HasDerivAt (fun θ => Φ (amplitude E.p (swirlAt E x θ η))) (-⟪E.q, (η x).val⟫_ℝ * d) 0 := by
  have h1 := Local.hasDerivAt_p_swirl E (η x) hp
  have h2 : |⟪E.p, (swirl E 0 (η x)).val⟫_ℝ| = amplitude E.p η x := by
    rw [Local.p_swirl, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
    rfl
  rw [← h2] at h
  have h3 := HasDerivAt.comp (0:ℝ) h h1
  simp only [Local.amplitude_swirlAt]
  exact h3.congr_deriv (mul_comm _ _)

/-- The chain rule for the second amplitude. -/
theorem hasDerivAt_second (hq : 0 < ⟪E.q, (η x).val⟫_ℝ)
    (h : HasDerivAt (fun t => Φ (update (amplitude E.q η) x t)) d (amplitude E.q η x)) :
    HasDerivAt (fun θ => Φ (amplitude E.q (swirlAt E x θ η))) (⟪E.p, (η x).val⟫_ℝ * d) 0 := by
  have h1 := Local.hasDerivAt_q_swirl E (η x) hq
  have h2 : |⟪E.q, (swirl E 0 (η x)).val⟫_ℝ| = amplitude E.q η x := by
    rw [Local.q_swirl, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_add]
    rfl
  rw [← h2] at h
  have h3 := HasDerivAt.comp (0:ℝ) h h1
  simp only [Local.amplitude_swirlAt]
  exact h3.congr_deriv (mul_comm _ _)

/-- The source η / R² of the potential equation, the negative quadrant
derivative of the weighted sum of the conditional means. -/
def source (β s : ℝ) (E : Axes N) (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ := amplitude E.q η x * pull β s (amplitude E.p η) Q g x / R ^ 2

theorem hasDerivAt_height_sum {a : Site → ℝ} (hβ : 0 ≤ β) (s : ℝ) (ha : ∀ x, 0 ≤ a x)
    (hx : 0 < a x) (Q : Finset Site) (g : Site → ℝ) :
    HasDerivAt (fun t => ∑ y ∈ Q, g y * height β s (update a x t) y) (pull β s a Q g x) (a x) := by
  have h1 (y : Site) : HasDerivAt (fun t => height β s (update a x t) y)
      ((if x = y then magnet β s a y else 0) + a y * response β s a x y) (a x) := by
    have h2 : HasDerivAt (fun t => update a x t y) (if x = y then 1 else 0) (a x) := by
      by_cases h : y = x
      · subst h
        simpa using hasDerivAt_id' (a y)
      · simpa [h, Ne.symm h] using hasDerivAt_const (a x) (a y)
    have h3 := h2.fun_mul (hasDerivAt_magnet hβ ha s hx y)
    simp only [update_eq_self] at h3
    exact h3.congr_deriv (by split_ifs <;> ring)
  refine (HasDerivAt.fun_sum fun y _ => (h1 y).const_mul (g y)).congr_deriv ?_
  simp only [pull, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun y _ => by ring)

/-- The source is the negative quadrant derivative of the sum of the means. -/
theorem hasDerivAt_sum_height (hβ : 0 ≤ β) (s : ℝ) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (Q : Finset Site) (g : Site → ℝ) :
    HasDerivAt (fun θ => ∑ y ∈ Q, g y * height β s (amplitude E.p (swirlAt E x θ η)) y)
      (-⟪E.q, (η x).val⟫_ℝ * pull β s (amplitude E.p η) Q g x) 0 :=
  hasDerivAt_first (Φ := fun a => ∑ y ∈ Q, g y * height β s a y) hp
    (hasDerivAt_height_sum hβ s (amplitude_nonneg E.p η) (abs_pos.mpr hp.ne') Q g)

/-- The equation of the potential at every inner angle. The first term collects
the jumps to the neighbours with the rates A x y and the absorption with the
rate q x, divided by the velocity v = M N. -/
theorem hasDerivAt_potential_angle (hβ : 0 ≤ β) (hs : 0 ≤ s) (hp : 0 < ⟪E.p, (η x).val⟫_ℝ)
    (hq : 0 < ⟪E.q, (η x).val⟫_ℝ) (hM : 0 < magnet β s (amplitude E.p η) x)
    (hN : 0 < magnet β s (amplitude E.q η) x) (hR : R ≠ 0) (Q : Finset Site) (g : Site → ℝ) :
    let U := potential β s (amplitude E.p η) R Q g
    HasDerivAt (fun θ => potential β s (amplitude E.p (swirlAt E x θ η)) R Q g x)
      ((s * height β s (amplitude E.q η) x * U x + ∑ y ∈ adjacent x,
        β * (height β s (amplitude E.q η) x * height β s (amplitude E.p η) y) * (U x - U y)) /
          (magnet β s (amplitude E.p η) x * magnet β s (amplitude E.q η) x) -
            source β s E R Q g x η) 0 := by
  intro U
  have h := hasDerivAt_first (Φ := fun a => potential β s a R Q g x) hp
    (hasDerivAt_potential hβ hs (amplitude_nonneg E.p η) hM hR Q g)
  refine h.congr_deriv ?_
  have h1 : ⟪E.q, (η x).val⟫_ℝ = amplitude E.q η x := (abs_of_pos hq).symm
  have h2 : ∑ y ∈ adjacent x, β * (height β s (amplitude E.q η) x * height β s (amplitude E.p η) y) *
      (U x - U y) = height β s (amplitude E.q η) x * (β * ∑ y ∈ adjacent x,
        height β s (amplitude E.p η) y * (U x - U y)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hM' := hM.ne'
  have hN' := hN.ne'
  rw [h2, h1, source, height]
  simp only [U]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
