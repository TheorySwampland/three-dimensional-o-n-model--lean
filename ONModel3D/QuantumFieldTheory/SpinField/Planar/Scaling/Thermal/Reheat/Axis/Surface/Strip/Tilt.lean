module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Matrix
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Price
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Power
import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Comparison
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! The ordinary cube bounds the tilted transfer over the entire band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt

open Filter StatisticalMechanics Cylinder Matrix
open Equator.Loop.Time
open Light.Slab
open Light.Slab.Tilt (budget)
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix

export Equator.Loop.Time.Light.Slab.Tilt (Layer w w_sq)

variable (β : Length.Band)

/-- The half-weight of a bond on the canonical angle table. -/
def edge (n : ℕ) : Angular.Bits n → Angular.Bits n → ℝ :=
  Skew.edge (β : ℝ) (Angular.canonical n)

/-- The tilted finite-angle partition with the three positive periods. -/
def Z (n : ℕ) (k l b : ℕ+) : ℝ :=
  Skew.Z (w n) (edge β n) k.val l.val b.val

/-- The product of the squared atomic weights gives the uniform counting law on the ordinary cube. -/
theorem total_eq (n : ℕ) (R : ℕ+) :
    Diagonal.total (L := R) (β : ℝ) (Angular.canonical n) (w n) (fun _ => 1) = Strip.Flat.Z β n R R R := by
  rw [Diagonal.total, Strip.Flat.Z, Light.Slab.Torus.partitionWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_one, Light.Slab.Torus.weightWith]
  have hw :
      (∏ s : Diagonal.Site R, (w n (u s))^2) = (Fintype.card (Diagonal.Site R → Angular.Bits n) : ℝ)⁻¹ := by
    simp only [w_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  rw [hw]
  rfl

/-- An even reference cube bounds the tilted partition at any larger periods with even final period. -/
theorem cube (n : ℕ) (k l b R : ℕ+) (hk : R ≤ k) (hl : R ≤ l) (hb : R ≤ b)
    (hr : Even R.val) (heb : Even b.val) :
    Skew.Z (w n) (edge β n) k.val l.val b.val ^ (R.val^3) ≤
      (Strip.Flat.Z β n R R R ^ 2) ^ (k.val*l.val*b.val) := by
  have hskew := Skew.cube (w n) (edge β n) (Skew.edge_symm (β : ℝ) (Angular.canonical n))
    (show R.val ≤ k.val from hk) (show R.val ≤ l.val from hl) (show R.val ≤ b.val from hb) hr heb
  have hflat : Skew.Z (w n) (edge β n) R.val R.val R.val ≤ Strip.Flat.Z β n R R R ^ 2 := by
    change Skew.Z (w n) (Skew.edge (β : ℝ) (Angular.canonical n)) R.val R.val R.val ≤ _
    rw [← Skew.trace_Z (β : ℝ) (Angular.canonical n) (w n) R.val R]
    simpa only [total_eq] using Diagonal.heat_le R (β : ℝ) (Angular.canonical n) (w n) hr
  exact hskew.trans (pow_le_pow_left₀ (Skew.Z_nonneg (w n) (edge β n) R.val R.val R.val) hflat _)

variable {δ C : ℝ}

/-- A common normalization for all positive diagonal times beyond the
reference width. Only the two cross-sectional periods have upper bounds. -/
theorem upper (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ R in Shape.widths, ∀ β : Length.Band, ∀ᶠ n in atTop, ∀ k l b : ℕ+,
      R ≤ k → R ≤ l → R ≤ b → l.val ≤ C*R.val → b.val ≤ C*R.val → Even b.val →
      Z β n k l b ≤ Real.exp (k.val * (2 * Strip.Flat.area β l b + δ)) := by
  have hh := Strip.Flat.bounds (show 0 < δ/(2*C^2) by positivity) zero_lt_one
  filter_upwards [hh,Shape.even] with R hR he β
  have hp : (R.val:ℝ) ≤ 1 * R.val := by rw [one_mul]
  filter_upwards [hR β R R R le_rfl le_rfl le_rfl hp hp hp] with n hn k l b hk hl hb hl' hb' heb
  have h₀ := Skew.Z_nonneg (w n) (edge β n) k.val l.val b.val
  have hr : 0 < R.val := R.pos
  apply (pow_le_pow_iff_left₀ h₀ (Real.exp_pos _).le (pow_pos hr 3).ne').mp
  refine (cube β n k l b R hk hl hb he heb).trans ?_
  rw [← Real.exp_log (Strip.Flat.Z_pos β n R R R), ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn.2.2 zero_le_two) (by positivity)) ?_
  exact budget (Nat.cast_pos.mpr hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hδ hC hl' hb'

variable (n : ℕ) (l b : ℕ+)

def half : Matrix (Layer n l b) (Layer n l b) ℝ := Skew.Q (w n) (edge β n) l.val b.val

def transfer : Matrix (Layer n l b) (Layer n l b) ℂ :=
  (half β n l b * (half β n l b)ᵀ).map Complex.ofRealHom

theorem transfer_pos : (transfer β n l b).PosSemidef := by
  have h : (half β n l b)ᵀ.map Complex.ofRealHom =
      ((half β n l b).map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [conjTranspose_apply]
  rw [transfer, Matrix.map_mul, h]
  exact posSemidef_self_mul_conjTranspose _

theorem transfer_trace (k : ℕ+) : (transfer β n l b ^ k.val).trace = Z β n k l b := by
  rw [transfer,← Matrix.map_pow,← AddMonoidHom.map_trace,Z,Skew.diagonal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Tilt
end
