module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Cube
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Endpoint
import Mathlib.Tactic

/-! The squared magnetization, and the resistance and fourth-moment inputs to the multiscale variance bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram (PeriodicConfig torusMean)
open FixedCenter.Large.Spectrum (step)

variable {N : ℕ+} {T : Type} [Fintype T]

def square (σ : PeriodicConfig N T) := ‖torusMean σ‖^2

def extensive (σ : PeriodicConfig N T) := (Fintype.card T : ℝ) * square σ

theorem continuous_square (N : ℕ+) (T : Type) [Fintype T] :
    Continuous (square (N := N) (T := T)) :=
  (PhaseDiagram.continuous_torusMean N T).norm.pow 2

theorem continuous_extensive (N : ℕ+) (T : Type) [Fintype T] :
    Continuous (extensive (N := N) (T := T)) :=
  (continuous_square N T).const_mul _

variable [AddCommGroup T]

def energy (β h : ℝ) (p : Site →+ T) (m : T → ℝ) (M : T → T → ℝ) (w : T → ℝ) :=
  h * (∑ i, m i * w i ^ 2) + β * ∑ i, ∑ j : Fin 3,
    M i (i + step p j) * (w i - w (i + step p j)) ^ 2

def price (h : ℝ) (p : Site →+ T) (m D : T → ℝ) (P : T → T) (w : T → ℝ) :=
  ∑ i, ((m i * (w i - w (P i))) ^ 2 + h * w (P i) ^ 2 +
    ∑ j : Fin 3, (w (P i) - w (P (i + step p j))) ^ 2) / D i

variable {Ω : Type} [MeasurableSpace Ω]

def Resistance (μ : Measure Ω) (β h : ℝ) (p : Site →+ T)
    (m : Ω → T → ℝ) (M : Ω → T → T → ℝ) (C : ℝ) : Prop :=
  ∃ (D : Ω → T → ℝ) (P : Ω → T → T),
    (∀ σ i, 0 < D σ i) ∧ (∀ i, Measurable (fun σ => D σ i)) ∧
    (∀ i, Integrable (fun σ => D σ i ^ 2) μ) ∧
    (∀ i, (∫ σ, D σ i ^ 2 ∂μ) ≤ C) ∧
    (∀ i j, MeasurableSet {σ | P σ i = j}) ∧
    ∀ᵐ σ ∂μ, ∀ w, price h p (m σ) (D σ) (P σ) w ≤ C * energy β h p (m σ) (M σ) w

def Blocks (μ : Measure Ω) (p : Site →+ T) (L : ℕ) (m f : Ω → T → ℝ) (C : ℝ) : Prop :=
  (∀ i, (∫ σ, f σ i ^ 4 ∂μ) ≤ C) ∧
  (∀ k : ℕ, 0 < k → k ≤ L → ∀ i : T,
    (∫ σ, (∑ x ∈ Typical.cube k, m σ (i + p x) * f σ (i + p x)) ^ 4 ∂μ) ≤ C * k^10) ∧
  (∫ σ, (∑ i, m σ i * f σ i) ^ 4 ∂μ) ≤ C * Fintype.card T ^ 2


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
