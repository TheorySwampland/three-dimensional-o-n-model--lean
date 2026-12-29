module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Cube.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Power
import ONModel3D.StatisticalMechanics.Cylinder.Diagonal.Comparison
import Mathlib.Data.Fintype.BigOperators

/-! # The tilted partition bounded by an ordinary cube -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics.Cylinder
open NonGaussian (betaChi)

/-- The product of the squared atomic weights gives the uniform counting law on the ordinary cube. -/
theorem total_eq (n : ℕ) (R : ℕ+) :
    Diagonal.total (L := R) betaChi (Angular.canonical n) (w n) (fun _ => 1) = Flat.Z n R R R := by
  rw [Diagonal.total, Flat.Z, Torus.partitionWith, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_one, Torus.weightWith]
  have hw :
      (∏ s : Diagonal.Site R, (w n (u s))^2) = (Fintype.card (Diagonal.Site R → Angular.Bits n) : ℝ)⁻¹ := by
    simp only [w_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
  rw [hw]
  rfl

/-- An even reference cube bounds the tilted partition at any larger periods with even final period. -/
theorem cube (n : ℕ) (k l b R : ℕ+) (hk : R ≤ k) (hl : R ≤ l) (hb : R ≤ b)
    (hr : Even R.val) (heb : Even b.val) :
    Skew.Z (w n) (edge n) k.val l.val b.val ^ (R.val^3) ≤
      (Flat.Z n R R R ^ 2) ^ (k.val*l.val*b.val) := by
  have hskew := Skew.cube (w n) (edge n) (Skew.edge_symm betaChi (Angular.canonical n))
    (show R.val ≤ k.val from hk) (show R.val ≤ l.val from hl) (show R.val ≤ b.val from hb) hr heb
  have hflat : Skew.Z (w n) (edge n) R.val R.val R.val ≤ Flat.Z n R R R ^ 2 := by
    change Skew.Z (w n) (Skew.edge betaChi (Angular.canonical n)) R.val R.val R.val ≤ _
    rw [← Skew.trace_Z betaChi (Angular.canonical n) (w n) R.val R]
    simpa only [total_eq] using Diagonal.heat_le R betaChi (Angular.canonical n) (w n) hr
  exact hskew.trans (pow_le_pow_left₀ (Skew.Z_nonneg (w n) (edge n) R.val R.val R.val) hflat _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
