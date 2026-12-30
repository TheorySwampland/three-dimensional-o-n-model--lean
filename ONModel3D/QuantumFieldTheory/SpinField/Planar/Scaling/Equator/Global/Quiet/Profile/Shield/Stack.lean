module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Alignment
import Mathlib.Tactic.Ring

/-! Successive pairs of annuli at fixed ratio. Each pair has the same
prescribed field. The last outer test starts outside the final pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed.Gap.Pressure

variable {Ω : Finset Site} {a : Site → ℝ} {R n : ℕ} {k : ℝ}

def radius (R n : ℕ) := 1024^n * R

theorem radius_ge (R n : ℕ) : R ≤ radius R n :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem radius_succ (R n : ℕ) : radius R (n+1) = radius (1024*R) n := by
  rw [radius,radius,pow_succ,mul_assoc]

def Stack (Ω : Finset Site) (a : Site → ℝ) (k : ℝ) (R n : ℕ) : Prop :=
  ∀ L : ℕ, R ≤ L → L ≤ 64 * radius R n → Annulus Ω a k L

theorem Stack.inner (h : Stack Ω a k R n) : Annulus Ω a k R :=
  h _ le_rfl ((radius_ge R n).trans (by omega))

theorem Stack.outer (h : Stack Ω a k R n) : Annulus Ω a k (64*R) :=
  h _ (by omega) (Nat.mul_le_mul_left _ (radius_ge R n))

theorem Stack.tail (h : Stack Ω a k R (n+1)) : Stack Ω a k (1024*R) n :=
  fun L hL hl => h L (by omega) (by rwa [radius_succ])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
end
