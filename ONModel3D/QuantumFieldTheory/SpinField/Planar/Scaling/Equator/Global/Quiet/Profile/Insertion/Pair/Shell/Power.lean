module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Compare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the power of a physical radius separate from the price
at unit radius. The estimates below will use only nonnegative
quantities, including the absolute values of signed readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

structure RadiusBound (r K p x : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ K * r^p

namespace RadiusBound

variable {r C D x y p q : ℝ}

theorem constant (r : ℝ) (hx : 0 ≤ x) : RadiusBound r x 0 x :=
  ⟨hx,by rw [rpow_zero,mul_one]⟩

theorem power (hr : 0 < r) (p : ℝ) : RadiusBound r 1 p (r^p) :=
  ⟨by positivity,by rw [one_mul]⟩

theorem scale (hr : 0 < r) (hx : 0 ≤ x) (p : ℝ) :
    RadiusBound r (x^p) p ((x*r)^p) :=
  ⟨by positivity,(mul_rpow hx hr.le).le⟩

theorem mul (hx : RadiusBound r C p x) (hy : RadiusBound r D q y) (hr : 0 < r) :
    RadiusBound r (C*D) (p+q) (x*y) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,
    (mul_le_mul hx.le hy.le hy.nonneg (hx.nonneg.trans hx.le)).trans_eq ?_⟩
  rw [rpow_add hr]
  ring

theorem left (hx : RadiusBound r C p x) (hy : 0 ≤ y) : RadiusBound r (y*C) p (y*x) :=
  ⟨mul_nonneg hy hx.nonneg,(mul_le_mul_of_nonneg_left hx.le hy).trans_eq (mul_assoc ..).symm⟩

theorem right (hx : RadiusBound r C p x) (hy : 0 ≤ y) : RadiusBound r (C*y) p (x*y) :=
  ⟨mul_nonneg hx.nonneg hy,(mul_le_mul_of_nonneg_right hx.le hy).trans_eq (by ring)⟩

theorem add (hx : RadiusBound r C p x) (hy : RadiusBound r D p y) :
    RadiusBound r (C+D) p (x+y) :=
  ⟨add_nonneg hx.nonneg hy.nonneg,(add_le_add hx.le hy.le).trans_eq (add_mul ..).symm⟩

theorem square (hx : RadiusBound r C p x) (hr : 0 < r) : RadiusBound r (C^2) (2*p) (x^2) := by
  rw [sq,sq,two_mul]
  exact hx.mul hx hr

theorem of_le (hx : RadiusBound r C p x) (hy : 0 ≤ y) (he : y ≤ x) :
    RadiusBound r C p y := ⟨hy,he.trans hx.le⟩

theorem weaken (hx : RadiusBound r C p x) (hr : r ∈ Ioc (0:ℝ) 1) (he : q ≤ p) :
    RadiusBound r C q x := by
  have hc := nonneg_of_mul_nonneg_left (hx.nonneg.trans hx.le) (rpow_pos_of_pos hr.1 p)
  exact ⟨hx.nonneg,hx.le.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hr.1 hr.2 he) hc)⟩

theorem change (hx : RadiusBound r C p x) (he : C = D) (hp : p = q) :
    RadiusBound r D q x := he ▸ hp ▸ hx

end RadiusBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
