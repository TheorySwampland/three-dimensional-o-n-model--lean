module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Contraction

/-! # Two-point weights in logarithmic radius -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Δ : ℝ} {x y z : Point 2}

def mass (Δ : ℝ) (x : Point 2) : ℝ := radius x ^ Δ

def edge (Δ : ℝ) (x y : Point 2) : ℝ :=
  mass Δ x * mass Δ y * radius (x-y) ^ (-2*Δ)

def cost (Δ : ℝ) : ℝ := (2:ℝ) ^ (2*Δ)

theorem cost_pos (Δ : ℝ) : 0 < cost Δ := Real.rpow_pos_of_pos (by norm_num) _

theorem mass_nonneg (Δ : ℝ) (x : Point 2) : 0 ≤ mass Δ x :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem mass_pos (Δ : ℝ) (hx : x ≠ 0) : 0 < mass Δ x :=
  Real.rpow_pos_of_pos (radius_pos hx) _

theorem mass_le (hd : 0 < Δ) (hx : radius x ≤ 1) : mass Δ x ≤ 1 :=
  Real.rpow_le_one (Real.sqrt_nonneg _) hx hd.le

theorem mass_sq (Δ : ℝ) (x : Point 2) : mass Δ x ^ 2 = radius x ^ (2*Δ) := by
  rw [mass, ← Real.rpow_mul_natCast (show 0 ≤ radius x from Real.sqrt_nonneg _),
    Nat.cast_two, mul_comm]

theorem mass_inv (Δ : ℝ) (hx : x ≠ 0) : mass Δ (inversion x) = (mass Δ x)⁻¹ := by
  rw [mass, inv_radius hx, Real.inv_rpow (radius_pos hx).le, mass]

theorem mass_scale (Δ : ℝ) {t : ℝ} (ht : 0 < t) (x : Point 2) :
    mass Δ (t • x) = t ^ Δ * mass Δ x := by
  rw [mass, radius_smul ht.le, Real.mul_rpow ht.le (show 0 ≤ radius x from Real.sqrt_nonneg _)]
  rfl

theorem edge_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ edge Δ x y :=
  mul_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem edge_self (hd : 0 < Δ) (x : Point 2) : edge Δ x x = 0 := by
  have he : -(2*Δ) ≠ 0 := by linarith
  simp [edge, radius, Real.zero_rpow he]

theorem edge_comm (Δ : ℝ) (x y : Point 2) : edge Δ x y = edge Δ y x := by
  rw [edge, edge, mul_comm (mass Δ x), ← radius_neg (x-y), neg_sub]

theorem edge_scale (Δ : ℝ) {t : ℝ} (ht : 0 < t) (x y : Point 2) :
    edge Δ (t • x) (t • y) = edge Δ x y := by
  rw [edge, edge, mass_scale Δ ht, mass_scale Δ ht,
    mul_mul_mul_comm, mul_comm (t^Δ * t^Δ), mul_assoc, Wick.outer_edge Δ ht]

theorem edge_inv (Δ : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    edge Δ (inversion x) (inversion y) = edge Δ x y := by
  have he := Wick.inner_edge Δ one_pos hx hy
  simp only [one_smul, Real.one_rpow, one_mul, ← mass_sq, mass_inv Δ hx, mass_inv Δ hy] at he
  rw [edge, edge, ← he, mass_inv Δ hx, mass_inv Δ hy]
  have hu := (mass_pos Δ hx).ne'
  have hv := (mass_pos Δ hy).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
