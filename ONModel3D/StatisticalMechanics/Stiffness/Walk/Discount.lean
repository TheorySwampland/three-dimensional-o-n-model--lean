module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ride
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The square of a solution of the equation of the paths. The angles which remain in
a finite set fall at unit rate during a stay, so a discount by these angles pays
for the product of the solution and its source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set
open Color hiding climb
open Mark (Axes)
open Directional (adjacent)
open scoped InnerProductSpace Classical

variable {N : ℕ+} {β κ : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N} {B : Finset Site}
  {V s : Site → SpinConfiguration N → ℝ}

theorem hasDerivAt_coordinates (h : η ∈ inner β E) (x : Site) :
    HasDerivAt (fun θ => amplitude E.p (swirlAt E x θ η) x) (-amplitude E.q η x) 0 ∧
      HasDerivAt (fun θ => amplitude E.q (swirlAt E x θ η) x) (amplitude E.p η x) 0 := by
  have hc := coordinate_of_covered (covered_of_inner h) x
  have hu (a : Site → ℝ) : HasDerivAt (fun t => update a x t x) 1 (a x) := by
    simp only [update_self]
    exact hasDerivAt_id _
  refine ⟨(hasDerivAt_first (Φ := fun a => a x) (h x).1 (hu _)).congr_deriv ?_,
    (hasDerivAt_second (Φ := fun a => a x) (h x).2.1 (hu _)).congr_deriv ?_⟩
  · rw [hc.2, mul_one]
  · rw [hc.1, mul_one]

theorem hasDerivAt_rest (h : η ∈ inner β E) (x : Site) :
    HasDerivAt (fun θ => rest E x (swirlAt E x θ η)) (-1) 0 := by
  have h1 := hasDerivAt_coordinates h x
  have hp := (inner_amplitude h x).1
  have hq := (inner_amplitude h x).2
  have h0 : amplitude E.q (swirlAt E x 0 η) x ≠ 0 := by
    rw [swirlAt_zero]
    exact hq.ne'
  refine (h1.1.fun_div h1.2 h0).arctan.congr_deriv ?_
  rw [swirlAt_zero]
  field_simp
  ring

theorem hasDerivAt_allowance (h : η ∈ inner β E) (hx : x ∈ B) :
    HasDerivAt (fun θ => allowance E B (swirlAt E x θ η)) (-1) 0 := by
  have h1 (y : Site) (_ : y ∈ B) : HasDerivAt (fun θ => rest E y (swirlAt E x θ η))
      (if y = x then -1 else 0) 0 := by
    by_cases hy : y = x
    · subst hy
      rw [ite_eq_left rfl]
      exact hasDerivAt_rest h y
    · rw [ite_eq_right hy]
      simp only [rest_forward_ne hy]
      exact hasDerivAt_const _ _
  refine (HasDerivAt.fun_sum h1).congr_deriv ?_
  rw [Finset.sum_ite_eq' B x, ite_eq_left hx]

theorem hasDerivAt_clock (κ : ℝ) (h : η ∈ inner β E) (hx : x ∈ B) :
    HasDerivAt (fun θ => clock κ E B (swirlAt E x θ η)) (clock κ E B η * κ) 0 := by
  refine (((hasDerivAt_allowance h hx).const_mul κ).neg.exp).congr_deriv ?_
  rw [Pi.neg_apply, swirlAt_zero, clock]
  ring

theorem rate_nonneg (hβ : 0 ≤ β) (E : Axes N) (x y : Site) (η : SpinConfiguration N) :
    0 ≤ rate β E x y η := by
  rw [rate]
  split_ifs
  · exact mul_nonneg hβ (mul_nonneg (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) x)
      (height_nonneg hβ le_rfl (amplitude_nonneg' _ _) y))
  · exact le_rfl

theorem speed_pos (h : η ∈ inner β E) (x : Site) : 0 < speed β E x η :=
  mul_pos (h x).2.2.1 (h x).2.2.2

/-- The discounted square of a solution lies below the equation with the square of
the source as loss. -/
theorem Solves.square (hβ : 0 ≤ β) (h : Solves β E V s x) (hx : x ∈ B) (hκ : 0 < κ)
    {r : Site → SpinConfiguration N → ℝ}
    (hr : ∀ η, r x η = clock κ E B η * (κ⁻¹ * s x η ^ 2)) :
    Below β E (fun y η => clock κ E B η * V y η ^ 2) r x := by
  intro η hη
  refine ⟨_, (hasDerivAt_clock κ hη hx).fun_mul ((h η hη).fun_pow 2), ?_⟩
  simp only [swirlAt_zero]
  have hv := speed_pos hη x
  have hc : 0 < clock κ E B η := Real.exp_pos _
  have h1 : (∑ y ∈ adjacent x, rate β E x y η * (V x η ^ 2 - V y η ^ 2)) / speed β E x η ≤
      2 * V x η * ((∑ y ∈ adjacent x, rate β E x y η * (V x η - V y η)) / speed β E x η) := by
    rw [mul_div_assoc', Finset.mul_sum]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) hv.le
    have h2 := mul_nonneg (rate_nonneg hβ E x y η) (sq_nonneg (V x η - V y η))
    linarith
  have h3 : 0 ≤ κ * V x η ^ 2 - 2 * V x η * s x η + κ⁻¹ * s x η ^ 2 := by
    have h4 := mul_nonneg hκ.le (sq_nonneg (V x η - κ⁻¹ * s x η))
    have h5 : κ * (V x η - κ⁻¹ * s x η) ^ 2 =
        κ * V x η ^ 2 - 2 * V x η * s x η + κ⁻¹ * s x η ^ 2 := by
      field_simp
      ring
    rwa [h5] at h4
  have h6 : drift β E (fun y η => clock κ E B η * V y η ^ 2) r x η =
      clock κ E B η * ((∑ y ∈ adjacent x, rate β E x y η * (V x η ^ 2 - V y η ^ 2)) /
        speed β E x η - κ⁻¹ * s x η ^ 2) := by
    rw [drift, hr, mul_sub, mul_div_assoc', Finset.mul_sum]
    refine congrArg (fun a => a / _ - _) (Finset.sum_congr rfl fun y _ => ?_)
    ring
  have h7 : clock κ E B η * κ * V x η ^ 2 + clock κ E B η *
      ((2:ℕ) * V x η ^ (2 - 1) * drift β E V s x η) = clock κ E B η * (κ * V x η ^ 2 +
        (2 * V x η * ((∑ y ∈ adjacent x, rate β E x y η * (V x η - V y η)) / speed β E x η) -
          2 * V x η * s x η)) := by
    rw [drift]
    push_cast
    ring
  rw [h6, h7]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
