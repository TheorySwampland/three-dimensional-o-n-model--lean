module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Meridian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Score

/-! Circular shoulder data in the physical coordinates of a single moving terminal window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Biarc
open Loop.Ratio (radius)
open Latitude (belt widths)
open scoped Pointwise RealInnerProductSpace

def sign (e : Bool) (a : ℝ) : ℝ := if e then a else -a

def face (e : Bool) (F E : Set ℂ) := if e then F else Eᶜ

/-- The left support can meet the right one at a small angle or can be
tangent to it. The active support on the left is the higher one. -/
def Bend (f g : Frame) (a b C h : ℝ) : Prop :=
  g.base = f.base ∧
    ((g.normal = f.normal ∧ b ≤ a) ∨
      (a = b ∧ 0 ≤ ⟪g.normal,f.tangent⟫ ∧ ‖g.normal-f.normal‖ ≤ C*h))

def profile (f g : Frame) (a b : ℝ) (y : Space) :=
  if ⟪f.tangent,y⟫ < 0 then g.score a y else f.score b y

structure Shoulder (C h l a b : ℝ) (z : ℂ) (F E : Set ℂ) (f g : Frame) : Prop where
  visible : -(2/3:ℝ) ≤ f.base 0
  close : ‖stereo z - f.base‖ ≤ C*h
  supports : Bend f g a b C h
  outside : ∀ y : ℂ, ‖stereo y - f.base‖ < l →
    C*h < ‖stereo y - f.base‖ →
    (0 < profile f g a b (stereo y) → y ∈ F) ∧
    (profile f g a b (stereo y) < 0 → y ∉ E)
  central : ∀ y : ℂ, ‖stereo y - f.base‖ ≤ C*h →
    (C^4*h^2 < f.score b (stereo y) → y ∈ F) ∧
    (f.score b (stereo y) < -(C^4*h^2) → y ∉ E)

structure Cut (n : ℕ) (C θ h l : ℝ) (F E : ℝ → Set ℂ) : Prop where
  motion : Motion n C θ h F E
  arms : ∃ (u v : ℝ) (e : Bool), |u| ≤ 1/100 ∧ |v| ≤ 1/100 ∧
    ∀ r ∈ widths, ∃ (z : ℂ) (f g : Frame),
      view θ r (E r) \ view θ r (F r) ⊆ closedBall z (C*h) ∧
      Shoulder C h l (sign e (Tip.bend (r+u))) (sign e (Tip.bend (r+v))) z
        (face e (view θ r (F r)) (view θ r (E r)))
        (face e (view θ r (E r)) (view θ r (F r))) f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
