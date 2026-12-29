module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Hankel.Delta
import Mathlib.Tactic.Ring

/-! Finite differences in the two coordinates of a double sequence. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

def dx (h : ℕ) : Module.End ℝ (ℕ → ℕ → ℝ) where
  toFun f i j := f i j - f (i+h) j
  map_add' f g := by
    funext i j
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext i j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def dy (h : ℕ) : Module.End ℝ (ℕ → ℕ → ℝ) where
  toFun f i j := f i j - f i (j+h)
  map_add' f g := by
    funext i j
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext i j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem dx_apply (h : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    dx h f i j = f i j - f (i+h) j := rfl

theorem dy_apply (h : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    dy h f i j = f i j - f i (j+h) := rfl

theorem dx_power (h n : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    (dx h ^ n) f i j = (delta h ^ n) (fun k => f k j) i := by
  induction n generalizing i with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' (dx h),pow_succ' (delta h)]
    change dx h ((dx h ^ n) f) i j = delta h ((delta h ^ n) (fun k => f k j)) i
    rw [dx_apply,delta_apply,ih,ih]

theorem dy_power (h n : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :
    (dy h ^ n) f i j = (delta h ^ n) (f i) j := by
  induction n generalizing j with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' (dy h),pow_succ' (delta h)]
    change dy h ((dy h ^ n) f) i j = delta h ((delta h ^ n) (f i)) j
    rw [dy_apply,delta_apply,ih,ih]

theorem dx_commute (a b : ℕ) : Commute (dx a) (dx b) := by
  show dx a * dx b = dx b * dx a
  apply LinearMap.ext
  intro f
  funext i j
  change dx a (dx b f) i j = dx b (dx a f) i j
  simp only [dx_apply,Nat.add_right_comm i a b]
  ring

theorem dy_commute (a b : ℕ) : Commute (dy a) (dy b) := by
  show dy a * dy b = dy b * dy a
  apply LinearMap.ext
  intro f
  funext i j
  change dy a (dy b f) i j = dy b (dy a f) i j
  simp only [dy_apply,Nat.add_right_comm j a b]
  ring

theorem dx_dy (a b : ℕ) : Commute (dx a) (dy b) := by
  show dx a * dy b = dy b * dx a
  apply LinearMap.ext
  intro f
  funext i j
  change dx a (dy b f) i j = dy b (dx a f) i j
  simp only [dx_apply,dy_apply]
  ring

theorem dx_double (h : ℕ) : dx (2*h) + (dx h)^2 = (2:ℝ) • dx h := by
  rw [pow_two]
  apply LinearMap.ext
  intro f
  funext i j
  change dx (2*h) f i j + dx h (dx h f) i j = (2:ℝ) * dx h f i j
  simp only [dx_apply,two_mul h,Nat.add_assoc]
  ring

theorem dy_double (h : ℕ) : dy (2*h) + (dy h)^2 = (2:ℝ) • dy h := by
  rw [pow_two]
  apply LinearMap.ext
  intro f
  funext i j
  change dy (2*h) f i j + dy h (dy h f) i j = (2:ℝ) * dy h f i j
  simp only [dy_apply,two_mul h,Nat.add_assoc]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
