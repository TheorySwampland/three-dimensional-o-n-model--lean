module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Scales
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scale

/-! On the periodic cube the entrance leaves the whole smaller
ball intact. The time estimate and both local comparisons may
therefore be read on the physical torus after removing the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open Filter NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal Scaling.Thermal.Length
open Weak (erase)
open Region (graph place position position_step recenter shifted_ball)

def critical : Band := ⟨betaChi, half_le_self betaChi_pos.le, le_rfl⟩

variable {P : Side} {s t l L B : ℕ} {ξ : ℝ}

theorem Scales.region (a : Scales critical ξ t)
    (hξ : 0 < ξ) (hl : 4 ≤ l) (hl' : l < L) (hL : 6 ≤ L) (hs : L*t ≤ s)
    (hP : 2*(4*s) < P.val)
    (hf : ∀ o : Cube P, ∀ q, q ≤ 1 → Jump.full (Region.graph P) q (place o) betaChi s)
    (ha : ∀ o : Cube P, ∀ q, q ≤ 1 → Anchor (Region.graph P) q (place o) betaChi a.A a.b s t L)
    (hd : ∀ o : Cube P, ∀ z ∈ box (2*s), ∀ y ∉ ball (l*t) (place o z),
      ∀ r, Fresh (ball (L*t) (place o z)) r → a.Data (Region.graph P) r (place o) z y s L) :
    Region.Labels P ξ a.cost s t l L B := by
  intro o S _ q hq h hh u _ _ f _ _ Q W _ z hz y r hr _
  have ht := a.near.trans ((show a.r ≤ 12*a.r by omega).trans a.spaced)
  have hst := (Nat.mul_le_mul_right t hL).trans hs
  have hclear : Fresh (ball (4*s) o) (Q ∘ some) :=
    ⟨hq.1,hq.2.1,fun i hi => hq.2.2 _ (ball_mono o (Nat.mul_le_mul_right _ hl) hi)⟩
  have hr' := recenter hP hs hz hclear hr

  have hy : y ∉ ball (l*t) (place o z) := by
    have hw := (Nat.mul_le_mul_right t hl'.le).trans hs
    rw [shifted_ball (by omega : 2*(2*s+l*t) < P.val) hz]
    exact Remote.entrance ht hl' hs hz (position_step (by omega : 2*(3*s+1) < P.val) o) hr
  have hu : r none = 0 := by
    rw [hr.clean, Pi.mul_apply, show erase (none : Option (Cube P)) = 0 from rfl, zero_mul]
  exact Label.extend _ S hh hr.entered.nonnegative hu
    (a.labels hξ hr'.1 hr'.2.1 hst hz (hf o _ hr'.2.1) (ha o _ hr'.2.1)
      (hd o z hz y hy _ hr'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
