module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan.Obstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

/-! Scanning quotients from regular left endpoints gives a uniform
subpower estimate. The slope at the left endpoint need only dominate
the requested exponent, and the size of the interval is arbitrary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan

open NonGaussian Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked.Series (indices)
open Charge (Regular)
open Region.Interval (value)
open Suffix (Bound Control Drift Time logPrice relative shifted)
local notation "χ" => dyadicLog (X betaChi)

variable {l : ℕ} {α δ η C : ℝ}

theorem power (hl : 4 ≤ l) (hδ : 0 < δ) (hη : δ ≤ η) (hC : 1 ≤ C) :
    ∃ A ≥ (1:ℝ), ∀ i n : ℕ, i ≤ n → Regular (X betaChi) (1+η) C (2^i) →
      value l n ≤ A * ((2:ℝ)^(n-i))^δ * value l i :=
  power_of_estimate hl hδ hη hC fun h => h.estimate

theorem drift (hl : 4 ≤ l) (hα : 0 < α) (b : ℕ) :
    Drift (logPrice l) (shifted (indices χ (1+α)) b) :=
  Suffix.drift_of_power hl hα b fun _ hδ =>
    power hl hδ.1 hδ.2 (Suffix.error_ge hα b)

theorem control (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/2)
    (ht : ∀ ε > (0:ℝ), ∃ r ≥ 4, ∃ B ≥ 1, ∃ b,
      Time (logPrice r) relative (indices χ (1+α)) ε B b) :
    Control l α :=
  Suffix.control hl hα hα' ht fun _ hr => drift hr hα

theorem bound (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/12)
    (ht : ∀ ε > (0:ℝ), ∃ r ≥ 4, ∃ B ≥ 1, ∃ b,
      Time (logPrice r) relative (indices χ (1+α)) ε B b) :
    Bound l α :=
  (control hl hα (by linarith) ht).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Scan
