module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Envelope

/-! Control all support equations on one moving system of spherical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace

def gap (a : ℝ) (x : Space) := √(1-a^2) - x 0

def errorSize (a : ℝ) (x : Space) := |gap a x| + a * |x 1| + a^2

def physical (θ : ℝ) (Q : ℝ → Stack.Portal.Rigid) (r : ℝ) (z : ℂ) :=
  Q r (Stack.Portal.lift (orbit (θ,r)) z)

def Allowed (b : ℝ) (c : ℝ) := c = 0 ∨ c = b ∨ c = -b

def Equation (θ a η b U : ℝ) (g : Chart) (Q : ℝ → Stack.Portal.Rigid) :=
  ∀ c, Allowed b c → ∀ h, h = 0 ∨ h = U → ∃ F : ℝ → Space → ℝ,
    (∀ x : Space, ‖x‖ = 1 → Tight (η * errorSize a x) (fun r => F r x)) ∧
    ∀ r ∈ widths, ∀ z : ℂ,
      let x := physical θ Q r z
      z ∈ Stack.shifted g r c h ↔ pitch a (radialSize θ g r) * gap a x + F r x < x 2

def Stable (E η ε δ : ℝ) :=
  ∀ {θ a u U b b₁ b₂ C β : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {P : ℝ → ℂ}
    {Q : ℝ → Stack.Portal.Rigid} {t v m n : ℝ → ℝ},
    θ ∈ belt → Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
    a ∈ Ioc (0:ℝ) (min u δ) → 0 ≤ U → U ≤ u → 0 < b → b*u ≤ δ*a^2 →
    Allowed b b₁ → Allowed b b₂ → b₁ ≠ b₂ →
    View E θ a ε g b₁ b₂ P Q t v m n → Exact E θ a g b₁ b₂ Q t v m n →
    Equation θ a η b U g Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
