module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Interval.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.History

/-! The two record comparisons used on a terminal interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open Filter
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram Scaling.Thermal.Length
open NonGaussian.Qualification (amplitude)
open Weak (level)
open Region.Interval (value)

def logPrice (l j : ℕ) := Real.logb 2 (value l j)

def relative (j : ℕ) :=
  amplitude (XY.freeState betaChi) (2^j) / level betaChi (2^j)^2

def shifted (E : Set ℕ) (b : ℕ) := E ∪ ((· + b) '' E)

def Drift (a : ℕ → ℝ) (H : Set ℕ) : Prop :=
  ∀ θ > (0:ℝ), ∃ C : ℝ, ∀ z ∈ H, ∀ n ≥ z, a n ≤ a z + C + θ*((n:ℝ)-z)

def Time (a q : ℕ → ℝ) (E : Set ℕ) (ε : ℝ) (B b : ℕ) : Prop :=
  ∀ W : ℕ, ∀ᶠ M : ℕ in atTop, ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, j ∈ E →
    ∀ i ∈ E, ∀ k ∈ E, j+M ≤ k → k ≤ i+W*M → i+B*(k-j) ≤ j →
      ε*q i < q j → a (k+b) ≤ max A (a j - (M:ℝ)/60)

def Loss (a q : ℕ → ℝ) (E : Set ℕ) (ε : ℝ) : Prop :=
  ∀ W : ℕ, ∀ᶠ M : ℕ in atTop, ∃ A : ℝ, ∀ᶠ j : ℕ in atTop, j ∈ E →
    ∀ i ∈ E, ∀ k ∈ E, i+10 ≤ j → j+M ≤ k → k ≤ j+W*M → j+31*(j-i) ≤ k →
      q j ≤ ε*q i → a k ≤ max A (a j - (M:ℝ)/60)

open NonGaussian.Budget (IsRecord dyadicLog)

def Bound (l : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n, IsRecord (dyadicLog (X betaChi)) (1+3*α) n → logPrice l n ≤ C

def Control (l : ℕ) (α : ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ C : ℝ, ∀ n, ∀ D : ℝ,
    (∀ i ≤ n, dyadicLog (X betaChi) i - (1+3*α)*i ≤
      dyadicLog (X betaChi) n - (1+3*α)*n + D) → logPrice l n ≤ C + ε*D

theorem Control.bound {l : ℕ} {α : ℝ} (h : Control l α) : Bound l α := by
  obtain ⟨C,hC⟩ := h 1 one_pos
  refine ⟨C,fun n hn => ?_⟩
  simpa only [mul_zero,add_zero] using hC n 0 (fun i hi => by rw [add_zero]; exact hn i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
end
