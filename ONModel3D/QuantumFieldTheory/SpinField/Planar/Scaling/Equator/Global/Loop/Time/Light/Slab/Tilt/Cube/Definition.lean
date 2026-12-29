module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical
public import ONModel3D.StatisticalMechanics.Cylinder.Skew.Square

/-! # Canonical finite-angle weights for tilted periodic boxes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics.Cylinder
open NonGaussian (betaChi)

/-- The square root of the weight of one angular atom. -/
def w (n : ℕ) : Angular.Bits n → ℝ :=
  fun _ => Real.sqrt ((Fintype.card (Angular.Bits n) : ℝ)⁻¹)

theorem w_sq (n : ℕ) (a : Angular.Bits n) : w n a ^ 2 = (Fintype.card (Angular.Bits n) : ℝ)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The half-weight of a bond on the canonical angle table. -/
def edge (n : ℕ) : Angular.Bits n → Angular.Bits n → ℝ :=
  Skew.edge betaChi (Angular.canonical n)

/-- The tilted finite-angle partition with the three positive periods. -/
def Z (n : ℕ) (k l b : ℕ+) : ℝ :=
  Skew.Z (w n) (edge n) k.val l.val b.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
