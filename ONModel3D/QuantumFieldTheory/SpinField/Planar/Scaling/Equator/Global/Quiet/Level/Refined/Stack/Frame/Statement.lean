module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Circle

/-! The two supporting disks in a common chord chart. The error terms
have the same small bound in value and in radial Lipschitz norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)

abbrev Rigid := Space ≃ₗᵢ[ℝ] Space

def Tight (e : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ r ∈ widths, |f r| ≤ e) ∧ Steady e f

def pitch (a r : ℝ) := cos r / √(sin r ^ 2 - a^2)

def place (a : ℝ) := triple √(1-a^2) (-a) 0

def above (a t m j : ℝ) (x : Space) :=
  t * (√(1-a^2) - x 0) + m * (x 1 - j) < x 2

structure View (E θ a ε : ℝ) (g : Chart) (b c : ℝ) (F : ℝ → ℂ)
    (Q : ℝ → Rigid) (t v m n : ℝ → ℝ) : Prop where
  orientation : ∀ r ∈ widths, ∀ x y, Q r (skew x y) = skew (Q r x) (Q r y)
  point : ∀ r ∈ widths, Q r (lift (orbit (θ,r)) (F r)) = place a
  first : ∀ r ∈ widths, ∀ z, z ∈ K g r b ↔ above a (t r) (m r) (-a) (Q r (lift (orbit (θ,r)) z))
  second : ∀ r ∈ widths, ∀ z, z ∈ K g r c ↔ above a (v r) (n r) a (Q r (lift (orbit (θ,r)) z))
  near_left : Tight (ε*a) (fun r => t r - pitch a (radialSize θ g r))
  near_right : Tight (ε*a) (fun r => v r - pitch a (radialSize θ g r))
  tilt_left : Tight (ε*a) m
  tilt_right : Tight (ε*a) n
  motion : ∀ r ∈ widths, ∀ s ∈ widths, ∀ x, ‖Q r x - Q s x‖ ≤ E*|r-s| *‖x‖

def Offer (C D ε δ E : ℝ) :=
  ∀ θ ∈ belt, ∀ {β X Y g}, Sweep C β X Y g → Wide θ g →
    (∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000) →
    ∀ u ∈ Ioc (0:ℝ) 10, ∀ a ∈ Ioc (0:ℝ) (min u δ),
      ∀ {b c : ℝ} {F : ℝ → ℂ}, |b| *u ≤ δ*a^2 → |c| *u ≤ δ*a^2 →
        Sampling D g u b F → ∃ Q t v m n, View E θ a ε g b c F Q t v m n

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
