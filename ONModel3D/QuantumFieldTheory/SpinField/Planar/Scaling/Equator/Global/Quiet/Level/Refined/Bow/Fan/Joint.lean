module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Shoulder

/-! Geometry used to pay for clipping the two contact points.
The two endpoint shoulders are read separately. In the central
window the same barrier covers both the original set and the
reference disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Set Metric Real Biarc
open Latitude (widths)
open Terminal (view sign face profile Bend)

def RimSet (w : ℝ) (X Y R : Set ℂ) : Prop :=
  ∃ K : Finset (ℂ × ℝ), K.card ≤ 12 ∧
    frontier X ∪ frontier Y ∪ frontier R ⊆ ⋃ i ∈ K, sphere i.1 i.2 ∧
    (∀ i ∈ K, ‖i.1‖ ≤ 1 ∧ 1/20 ≤ i.2 ∧ i.2 ≤ 1) ∧
    ∀ i ∈ K, ∀ j ∈ K, i ≠ j → w^3 ≤ dist i j

def Shoulder (C θ w l : ℝ) (p : ℝ → ℂ) (Z R : ℝ → Set ℂ) : Prop :=
  ∃ (u v : ℝ) (e : Bool), |u| ≤ 1/100 ∧ |v| ≤ 1/100 ∧
    ∀ r ∈ widths, ∃ (f g : Frame),
      let a := sign e (Tip.bend (r+u))
      let b := sign e (Tip.bend (r+v))
      let z := Level.orbit (θ,r) • p r
      let A := face e (view θ r (Z r)) (view θ r (Z r))
      let B := face e (view θ r (R r)) (view θ r (R r));
      (-(2/3:ℝ) ≤ f.base 0) ∧ ‖stereo z - f.base‖ ≤ (C/100)*w ∧ Bend f g a b C w ∧
      (∀ y : ℂ, ‖stereo y - f.base‖ < l → C*w < ‖stereo y - f.base‖ →
        (0 < profile f g a b (stereo y) → y ∈ A) ∧
        (profile f g a b (stereo y) < 0 → y ∉ A)) ∧
      ∀ y : ℂ, ‖stereo y - f.base‖ ≤ C*w →
        (C^4*w^2 < f.score b (stereo y) → y ∈ A ∩ B) ∧
        (f.score b (stereo y) < -(C^4*w^2) → y ∉ A ∪ B)

def Ends (C θ w l : ℝ) (g : Chart) (Z : ℝ → Set ℂ) :=
  Shoulder C θ w l g.start Z g.disk ∧ Shoulder C θ w l g.finish Z g.disk

structure Joint (C θ w l : ℝ) (g : Chart) (X Y : ℝ → Set ℂ) : Prop where
  separation : ∀ r ∈ widths, 100*l ≤ dist (g.start r) (g.finish r)
  support : ∀ r ∈ widths, RimSet w (X r) (Y r) (g.disk r)
  origin : ∀ r ∈ widths, 0 ∈ g.disk r
  later : ∀ r ∈ widths, ∀ s ∈ widths, ∀ x ∈ X r ∪ Y r ∪ g.disk r,
    r + (C/10)*w*reach (g.start r) (g.finish r) x < s →
      x ∈ X s ∩ Y s ∩ g.disk s
  left : Ends C θ w l g X
  right : Ends C θ w l g Y
  both : Ends C θ w l g (fun r => X r ∩ Y r)
  either : Ends C θ w l g (fun r => X r ∪ Y r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
