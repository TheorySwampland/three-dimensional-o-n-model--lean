module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Alternative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix.Transfer

/-! The two alternatives reduce the price estimate to the time
comparison and the interval estimate. The enlargement of the time
comparison may depend on the fixed ratio threshold, and need not
be the enlargement for which the result is requested. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix

open NonGaussian NonGaussian.Budget StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length (X dyadic_upper)
open Scaling.Thermal.Length.Marked.Series (indices)
open NonGaussian.Threshold (betaChi_pos)
local notation "χ" => dyadicLog (X betaChi)

variable {l r B b : ℕ} {α ε : ℝ}

theorem at_width (hα : 0 < α) (hB : 1 ≤ B)
    (ht : Time (logPrice r) relative (indices χ (1+α)) ε B b)
    (hl : Loss (logPrice r) relative (indices χ (1+α)) ε)
    (hd : Drift (logPrice r) (shifted (indices χ (1+α)) b)) :
    Control r α := by
  intro τ hτ
  have hβ : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  rw [show 1+3*α = 1+α+2*α by ring]
  exact approximate (dyadic_upper hβ) (by positivity) hα hB ht hl hd hτ


theorem control (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/2)
    (ht : ∀ ε > (0:ℝ), ∃ r ≥ 4, ∃ B ≥ 1, ∃ b,
      Time (logPrice r) relative (indices χ (1+α)) ε B b)
    (hd : ∀ r ≥ 4, ∀ b, Drift (logPrice r) (shifted (indices χ (1+α)) b)) :
    Control l α := by
  obtain ⟨ε,hε,h⟩ := loss hα hα'
  obtain ⟨r,hr,B,hB,b,he⟩ := ht ε hε
  exact (at_width hα hB he (h r hr) (hd r hr b)).transfer hl hr hα.le

theorem bound (hl : 4 ≤ l) (hα : 0 < α) (hα' : α < 1/2)
    (ht : ∀ ε > (0:ℝ), ∃ r ≥ 4, ∃ B ≥ 1, ∃ b,
      Time (logPrice r) relative (indices χ (1+α)) ε B b)
    (hs : ∀ r ≥ 4, ∀ b, Retention r α b) : Bound l α :=
  (control hl hα hα' ht (fun r hr b => (hs r hr b).drift hr hα)).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Suffix
