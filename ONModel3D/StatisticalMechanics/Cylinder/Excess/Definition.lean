module

public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Physical
import Mathlib.Tactic

/-! At the doubled width, multiply the scaled field by four to keep the physical field fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess

open Filter MeasureTheory
open scoped Topology

variable {N L R : ℕ+} {β ρ m δ ε : ℝ}

def lower (δ : ℝ) (L : ℕ+) := (L.val:ℝ)^(-δ)

def upper (δ : ℝ) (L : ℕ+) := (L.val:ℝ)^δ

def gap (N L : ℕ+) (β ρ m t : ℝ) :=
  Shape.logAt N (2*L) β ρ m 1 (4*t) - 8 * Shape.logAt N L β ρ m 1 t

def High (N : ℕ+) (β ρ m : ℝ) (t : ℕ+ → ℝ) : Prop :=
  Tendsto (fun L => gap N L β ρ m (t L)) Shape.widths (𝓝 0)

def pressure (N L : ℕ+) (β : ℝ) :=
  Real.log (Spectral.partition N L β L.val) / (L.val:ℝ)^3

def bulk (N : ℕ+) (β : ℝ) :=
  sInf {p : ℝ | ∃ L : ℕ+, Even L.val ∧ p = pressure N L β}

theorem twice_val (L : ℕ+) : ((2*L : ℕ+).val:ℝ) = 2 * (L.val:ℝ) := by simp

theorem field_double (L : ℕ+) (ρ m t : ℝ) :
    Shape.field (2*L) ρ m (4*t) = Shape.field L ρ m t := by
  rw [Shape.field, Shape.field, twice_val]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← mul_assoc m, mul_inv_rev, mul_inv_rev,
    mul_inv_rev]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Excess
end
