module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Density
import Mathlib.Tactic.Ring

/-! The simultaneous redraw uses the two fixed marginal laws, even
after fixing the exterior pattern. Each exterior slice retains its mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Finset Redraw

variable {A B K L : Type} [Fintype A] [Fintype B] [DecidableEq K] [DecidableEq L]

def rate (a : A → K) (u : A → ℝ) (x : A) := u x / mass a u (a x)

def joint (a : A → K) (b : B → L) (u : A → ℝ) (v : B → ℝ) (p : A × B → ℝ)
    (x : A × B) :=
  rate a u x.1 * rate b v x.2 * mass (Prod.map a b) p (Prod.map a b x)

theorem joint_eq (a : A → K) (b : B → L) {u : A → ℝ} {v : B → ℝ} {p r : A × B → ℝ}
    (hr : ∀ x, p x = u x.1 * v x.2 * r x) (x : A × B) :
    joint a b u v p x = u x.1 * v x.2 *
      mean (Prod.map a b) (fun y => u y.1 * v y.2) r (Prod.map a b x) := by
  rw [joint, rate, rate, div_mul_div_comm, mean, smul_eq_mul, mass_prod]
  simp only [weighted, mass, smul_eq_mul, ← hr, Prod.map, div_eq_mul_inv, mul_assoc]

variable [Fintype K] [Fintype L]

omit [Fintype L] in
theorem error (a : A → K) (b : B → L) {u : A → ℝ} {v : B → ℝ} {p r : A × B → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (hr : ∀ x, p x = u x.1 * v x.2 * r x) :
    (∑ x, |p x - joint a b u v p x|) ≤
      (∑ x, |p x - redrawLeft a u p x|) + ∑ x, |p x - redrawRight b v p x| := by
  refine le_trans (le_of_eq ?_) (density_error a b hu hv hr)
  apply sum_congr rfl
  intro x _
  rw [joint_eq a b hr, hr x, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (hu _) (hv _))]

private theorem sum_mean (a : A → K) {u : A → ℝ} (hu : ∀ x, 0 ≤ u x) (r : A → ℝ) :
    (∑ x, u x * mean a u r (a x)) = ∑ x, u x * r x := by
  rw [← sum_fiberwise univ a (fun x => u x * mean a u r (a x)),
    ← sum_fiberwise univ a (fun x => u x * r x)]
  refine sum_congr rfl fun k _ => ?_
  have hm := mass_smul_mean (f := a) hu r k
  simp only [smul_eq_mul, mass, weighted, sum_mul] at hm
  exact (sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]).trans hm

theorem total (a : A → K) (b : B → L) {u : A → ℝ} {v : B → ℝ} {p r : A × B → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ y, 0 ≤ v y) (hr : ∀ x, p x = u x.1 * v x.2 * r x) :
    (∑ x, joint a b u v p x) = ∑ x, p x := by
  simp_rw [joint_eq a b hr]
  exact (sum_mean (Prod.map a b) (u := fun x => u x.1 * v x.2)
    (fun _ => mul_nonneg (hu _) (hv _)) r).trans
      (sum_congr rfl fun x _ => (hr x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
