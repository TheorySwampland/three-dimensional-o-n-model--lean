module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Tactic.Linarith

/-! Original lattice readings for the nonzero starting vector. The
power transfer and the predictions use the same finite free boxes as
the fixed stress construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Stress.Fixed Filter Set MeasureTheory Real
open scoped Topology

def terminal (t : ℝ) : ℕ := ⌊exp t⌋₊

def initial (r t : ℝ) : ℕ := ⌊r * terminal t⌋₊

theorem tendsto_terminal : Tendsto terminal atTop atTop :=
  tendsto_nat_floor_atTop.comp tendsto_exp_atTop

theorem tendsto_initial {r : ℝ} (hr : 0 < r) : Tendsto (initial r) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp tendsto_terminal).const_mul_atTop hr)

/-- One component can be selected at each time to bound the total
signal. Its support is small compared to the physical scale. -/
structure Template (b : ℝ → ℝ) where
  X : ℝ → Observable
  A : ℝ
  pos : 0 < A
  bounded : ∀ᶠ t in atTop, IsBoundedObservable (X t)
  localize : ∀ r > 0, ∀ᶠ t in atTop, DependsOn (X t) (box (initial r t) : Set Site)
  read : ∀ᶠ t in atTop, b t ≤ A * prediction (X t) (terminal t)

variable {b : ℝ → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- The single-mirror estimate used with exponent eight. -/
structure Transfer (μ : ProbabilityMeasure (SpinConfiguration 2)) where
  D : ℝ
  pos : 0 < D
  estimate : Shell.Transfers μ 8 D

theorem exists_transfer (hd : Shell.Detects μ) (ht : Current.BoundedTwist) :
    Nonempty (Transfer μ) := by
  obtain ⟨D, hD, he⟩ := hd.transfers (Construction.predictionComparison ht)
    (show (0 : ℝ) ≤ 8 by norm_num)
  exact ⟨D, hD, he⟩

/-- Starting wall and intermediate mirror data. The latter may be
available only on sequences with a limiting physical mirror distance. -/
structure Observed (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (t a : ℕ → ℝ) (r B : ℝ) : Prop where
  wall : ∀ᶠ i in atTop, prediction (T.X (t i)) (initial r (t i)) ≤ T.A * a i / r ^ 5
  mirror : ∀ (k h : ℕ → ℕ), Tendsto k atTop atTop →
    (∀ᶠ i in atTop, 2 * initial r (t (k i)) ≤ h i ∧ h i ≤ terminal (t (k i))) →
    ∀ u ∈ Icc r 1, Tendsto (fun i => (h i : ℝ) / terminal (t (k i))) atTop (𝓝 u) →
    ∀ ε > 0, ∀ᶠ i in atTop,
      Shell.mirror μ (T.X (t (k i))) (h i) ≤ T.A * a (k i) * (B + ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
