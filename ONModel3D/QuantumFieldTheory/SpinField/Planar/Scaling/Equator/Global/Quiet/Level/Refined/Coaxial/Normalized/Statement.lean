module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Equation

/-! Keep the factor comparing the normalized inequality with
the actual planar score. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

def Quantified (E θ a η b U : ℝ) (g : Chart) (Q : ℝ → Rigid) :=
  ∀ c, Allowed b c → ∀ h, h = 0 ∨ h = U → ∃ F : ℝ → Space → ℝ,
    (∀ x : Space, ‖x‖ = 1 → Tight (η * errorSize a x) (fun r => F r x)) ∧
    ∃ k : ℝ → ℝ, ∀ r ∈ widths, k r ∈ Icc (1/(10*E)) (10*E) ∧
      ∀ z : ℂ, let x := physical θ Q r z
               let o := orbit (θ,r)
               k r * (pitch a (radialSize θ g r) * gap a x + F r x - x 2) =
                 residual o g r c z - 2*c*h*(2*o^2/(4+‖o • z‖^2))

def Quantitative (E η ε δ : ℝ) :=
  ∀ {θ a u U b b₁ b₂ C β : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {P : ℝ → ℂ}
    {Q : ℝ → Rigid} {t v m n : ℝ → ℝ},
    θ ∈ belt → Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
    a ∈ Ioc (0:ℝ) (min u δ) → 0 ≤ U → U ≤ u → 0 < b → b*u ≤ δ*a^2 →
    Allowed b b₁ → Allowed b b₂ → b₁ ≠ b₂ →
    View E θ a ε g b₁ b₂ P Q t v m n → Exact E θ a g b₁ b₂ Q t v m n →
    Quantified E θ a η b U g Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
