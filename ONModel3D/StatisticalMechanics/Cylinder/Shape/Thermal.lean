module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Weak
import Mathlib.Tactic

/-! The image term linear in the time aspect ratio cancels in the relative pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

def thermal (r : ℕ) (t : ℝ) :=
  -2 * Real.log (1 - Real.exp (-(r : ℝ) * √t)) - 2 * ∑' k : Mode, shifted r t k

def defect (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  logAt N L β ρ m r t - r * logAt N L β ρ m 1 t -
    d N * (thermal r t - r * thermal 1 t)

def Matched (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] : Prop :=
  ∃ t : ℕ+ → ℝ, Tendsto t widths (𝓝[>] 0) ∧
    Tendsto (fun L => (L.val : ℝ) * t L) widths atTop ∧
    SmallEndpoint N β ρ m r t ∧ SmallEndpoint N β ρ m 1 t ∧
    Tendsto (fun L => defect N L β ρ m r (t L)) widths (𝓝 0)

theorem thermal_eq (r : ℕ) (t : ℝ) :
    thermal r t = F r t - r * surface t := by
  unfold thermal F
  ring

theorem thermal_relative (r : ℕ) (t : ℝ) :
    thermal r t - r * thermal 1 t = F r t - r * F 1 t := by
  rw [thermal_eq, thermal_eq, Nat.cast_one]
  ring

omit [NeZero r] in
theorem signal_limit {t : ℕ+ → ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hl : Tendsto (fun L => (L.val : ℝ) * t L) widths atTop) :
    Tendsto (fun L => signal L ρ r (t L)) widths atTop := by
  refine (hl.const_mul_atTop (mul_pos hρ (Nat.cast_pos.mpr hr))).congr fun L => ?_
  rw [signal, mul_assoc (ρ * (r : ℝ))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
