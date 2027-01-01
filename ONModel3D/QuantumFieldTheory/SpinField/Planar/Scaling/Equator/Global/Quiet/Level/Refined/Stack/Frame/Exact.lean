module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Statement

/-! Keep the normalization of each supporting pole. Affine combinations
of the two equations recover the other members of the pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

def value (a t m j : ℝ) (x : Space) :=
  t * (√(1-a^2) - x 0) + m * (x 1 - j) - x 2

def residual (o : ℝ) (g : Chart) (r b : ℝ) (z : ℂ) :=
  (2*o^2/(4+‖o • z‖^2)) *
    (‖z-g.center r‖^2 - (g.radius r)^2 - 2*b*⟪normal g r,z-g.center r⟫)

def Factor (E θ a : ℝ) (g : Chart) (b j : ℝ)
    (Q : ℝ → Rigid) (t m : ℝ → ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ r ∈ widths, k r ∈ Icc (1/E) E) ∧ Steady E k ∧
    ∀ r ∈ widths, ∀ z, k r * value a (t r) (m r) j (Q r (lift (orbit (θ,r)) z)) =
      residual (orbit (θ,r)) g r b z

def Exact (E θ a : ℝ) (g : Chart) (b c : ℝ)
    (Q : ℝ → Rigid) (t v m n : ℝ → ℝ) : Prop :=
  Factor E θ a g b (-a) Q t m ∧ Factor E θ a g c a Q v n

def ExactOffer (C D ε δ E : ℝ) :=
  ∀ θ ∈ belt, ∀ {β X Y g}, Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
    ∀ u ∈ Ioc (0:ℝ) 10, ∀ a ∈ Ioc (0:ℝ) (min u δ),
      ∀ {b c : ℝ} {F : ℝ → ℂ}, |b| * u ≤ δ*a^2 → |c| * u ≤ δ*a^2 →
        Sampling D g u b F → ∃ Q t v m n, View E θ a ε g b c F Q t v m n ∧ Exact E θ a g b c Q t v m n

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
