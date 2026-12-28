module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Capacity
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Mono
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! A lower bound at every real imaginary rotation, with no small-angle
restriction. The XY radii are one, so the angular table has the exact
curvature of the finite spin integral. A gradient of any profile constant
on each end reads the corresponding squared difference times the mixed
response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open NonGaussian StatisticalMechanics
open FixedCenter.Large (curvature)
open FixedCenter.Large.Plane (charge coupling localCurvature tableCurvature)
open Stiffness.Slab (act)
open Susceptibility.Ray (axes)

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {J : E → ℝ} {w : V → ℝ}

/-- The real curvature and the angular table curvature use the same
normalization, including both the contact and current terms. -/
theorem planar_curvature (J : E → ℝ) (w : V → ℝ) (a : E → ℝ) :
    curvature (N := 2) u v J 0 1 (act 0 u v J w) a =
      tableCurvature (charge u v) (Sum.elim J w) (Sum.elim a 0) := by
  have he : localCurvature (N := 2) 0 1 u v J w a =
      fun _ => tableCurvature (charge u v) (Sum.elim J w) (Sum.elim a 0) := by
    funext σ
    have hc : coupling 0 1 u v J w σ = Sum.elim J w := by
      funext k
      cases k <;> simp [coupling, Susceptibility.Ray.radius_eq_one]
    rw [localCurvature, hc]
  have h := Stiffness.Spectator.mean_curvature_field (u := u) (v := v) (J := J) (h := w)
    (U := 0) axes (fun _ _ => rfl) continuous_const a
  rw [Susceptibility.Ray.energy_eq, he, LayerBridge.Capacity.mean_const
    (Stiffness.Slab.continuous_act _ _ _ _ _)] at h
  exact h.symm

theorem half_le_log_tilt (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) (a : E → ℝ) :
    curvature (N := 2) u v J 0 1 (act 0 u v J w) a / 2 ≤
      Real.log (Susceptibility.Ray.tilt u v J w a) := by
  rw [planar_curvature]
  have hn : ∀ k, 0 ≤ Sum.elim J w k := by
    rintro (e|x)
    exacts [hJ e, hw x]
  exact (FixedCenter.Large.Plane.curvature_bounds (charge u v) hn _).2

end Graph

variable {Λ : Finset Site} {f g : ↥Λ → ℝ} {b : ℝ} {p : ↥Λ → ℝ}

/-- Only pairs in opposite end supports contribute to the gradient
response. The two orders in the sum cancel the factor one half. -/
theorem gradient_curvature (hf : ∀ x, f x ≠ 0 → p x = b) (hg : ∀ x, g x ≠ 0 → p x = 0) :
    curvature (graph Λ).left (graph Λ).right (graph Λ).coupling 0 1 (action Λ (f + g))
        (fun e => p ((graph Λ).right e) - p ((graph Λ).left e)) =
      b ^ 2 * cross Λ f g := by
  let K := transverse Λ (f + g)
  have he (x y : ↥Λ) :
      (f + g) x * (f + g) y * (p x - p y) ^ 2 =
        b ^ 2 * (f x * g y + f y * g x) := by
    have ht (s t : ℝ) (hs : s ≠ 0 → p x = b) (ht : t ≠ 0 → p y = b) :
        s * t * (p x - p y) ^ 2 = 0 := by
      by_cases hx : s = 0
      · simp [hx]
      by_cases hy : t = 0
      · simp [hy]
      simp [hs hx, ht hy]
    have h₁ := ht _ _ (hf x) (hf y)
    have h₂ : g x * g y * (p x - p y) ^ 2 = 0 := by
      by_cases hx : g x = 0
      · simp [hx]
      by_cases hy : g y = 0
      · simp [hy]
      simp [hg x hx, hg y hy]
    have hm (i j : ↥Λ) : f i * g j * (p i - p j) ^ 2 = b ^ 2 * (f i * g j) := by
      by_cases hi : f i = 0
      · simp [hi]
      by_cases hj : g j = 0
      · simp [hj]
      rw [hf i hi, hg j hj, sub_zero, mul_comm]
    have h₃ := hm y x
    rw [sub_sq_comm] at h₃
    simp only [Pi.add_apply]
    linarith only [h₁, h₂, hm x y, h₃]
  have hs : (∑ x, ∑ y, f y * g x * K x y) = cross Λ f g := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact congrArg (f x * g y * ·) (Stiffness.Slab.kernel_comm _ _)
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [action, Stiffness.Slab.profile_curvature axes]
  have he' : 2 * (b ^ 2 * cross Λ f g) =
      b ^ 2 * (cross Λ f g + ∑ x, ∑ y, f y * g x * K x y) := by
    rw [hs]
    ring
  rw [he']
  simp only [cross, Finset.mul_sum, ← Finset.sum_add_distrib, he]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change b ^ 2 * (f x * g y + f y * g x) * K x y =
    b ^ 2 * (f x * g y * K x y + f y * g x * K x y)
  ring

def gradientGain (Λ : Finset Site) (w p : ↥Λ → ℝ) : ℝ :=
  Real.log (Susceptibility.Ray.tilt (graph Λ).left (graph Λ).right (graph Λ).coupling w
    (fun e => p ((graph Λ).right e) - p ((graph Λ).left e)))

theorem cross_le_gain (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hp : ∀ x, f x ≠ 0 → p x = b) (hq : ∀ x, g x ≠ 0 → p x = 0) :
    b ^ 2 * cross Λ f g / 2 ≤ gradientGain Λ (f + g) p := by
  rw [← gradient_curvature hp hq]
  exact half_le_log_tilt _ _ (graph Λ).nonneg (fun x => add_nonneg (hf x) (hg x)) _

/-- On the standard cylinder this lower bound holds with no restriction
on the profile between the two faces. -/
theorem standard_le_gain {R : ℕ} {q : ↥(standardCylinder R) → ℝ}
    (ht : ∀ x : ↥(standardCylinder R), x.val 0 = (R : ℤ) → q x = b)
    (hb : ∀ x : ↥(standardCylinder R), x.val 0 = -(R : ℤ) → q x = 0) :
    b ^ 2 * standardCurvature R / 2 ≤
      gradientGain (standardCylinder R) (face _ R + face _ (-(R : ℤ))) q := by
  rw [standard_eq]
  exact cross_le_gain (face_nonneg _) (face_nonneg _)
    (fun x hx => ht x (by by_contra h; exact hx (ite_eq_right h)))
    (fun x hx => hb x (by by_contra h; exact hx (ite_eq_right h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
