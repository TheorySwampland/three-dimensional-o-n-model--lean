module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale

/-! Finite tests at the actual temperature: a one-root estimate,
a source at first entrance, and a two-charge average. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired


open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open Thermal.Length.Arrival (average)
open NonGaussian.Bridge.Chain.Signed (environment)
open Thermal.Ring.Patch (fixed)

open Current.Twist.Row.Jump (mean)
open Filter

def First (B : ℝ) : Prop :=
  ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → s ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
    score β s (d+1) N ≤ B * (Thermal.Length.Weak.level β d / Thermal.Length.Weak.level β s)

def Average (A : ℝ) : Prop :=
  ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
    average (graph β d N) (box (3*s)) (Thermal.Length.Weak.sample N) none none 1 ≤
      A * axial (XY.freeState β) s * (amplitude (XY.freeState β) d / amplitude (XY.freeState β) s)

def Port (K : ℝ) : Prop :=
  ∀ (β : Length.Band) (s d : ℕ), 1 ≤ s → 4096*s ≤ d → (d:ℝ)*m β ≤ 1 → ∀ᶠ N : ℕ in atTop,
    ∀ q : Option ↥(box N) → ℝ, 0 ≤ q → q ≤ 1 →
    (∀ i ∈ Trial.Wired.Pair.inner (8*s) N, q i = 1) → ∀ u ∈ Trial.Wired.Pair.inner (8*s) N,
    (∃ z, z ∉ Trial.Wired.Pair.inner (8*s) N ∧ (graph β d N).jump z u ≠ 0) →
      fixed (environment (graph β d N) q) u (Trial.Wired.Pair.inner s N) ≤
        K / Scale.leg (XY.freeState β) s * mean (graph β d N) q (Thermal.Length.Weak.sample N) (box (3*s)) u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired
