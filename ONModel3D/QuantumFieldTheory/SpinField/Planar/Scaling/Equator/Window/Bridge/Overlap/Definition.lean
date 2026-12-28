module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A deterministic two-site envelope independent of every Gaussian mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {r : ℕ} {x y : Site} {S : Finset Site} {ν : ℝ}

/-- Inverse separation, truncated at the scale of a single lattice bond. -/
def proximity (r : ℕ) (x y : Site) := max 1 ((r:ℝ) / max 1 (dist x y))

def edge (r : ℕ) (S : Finset Site) (x y : Site) :=
  max (ratio r S x) (proximity r x y)

def product (r : ℕ) (S : Finset Site) (x y : Site) :=
  edge r S x y * edge r S y x

/-- Interpolation between the ordinary-bridge first moment and the
eighth moment after pinning the exterior of both cubes. -/
def kernel (ν : ℝ) (r : ℕ) (S : Finset Site) (x y : Site) :=
  proximity r x y ^ (12*ν/7) * product r S x y ^ (8*ν/7)

def exponent (ν : ℝ) := (ν + 3/4)/(2*ν)

theorem exponent_gt (h : 1/2 ≤ ν) (h' : ν < 3/4) : 1 < exponent ν := by
  unfold exponent
  have hp : 0 < ν := by linarith only [h]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [h']

theorem proximity_one (r : ℕ) (x y : Site) : 1 ≤ proximity r x y := le_max_left ..

theorem proximity_pos (r : ℕ) (x y : Site) : 0 < proximity r x y :=
  zero_lt_one.trans_le (proximity_one ..)

theorem proximity_symm (r : ℕ) (x y : Site) : proximity r x y = proximity r y x := by
  rw [proximity,proximity,dist_comm]

theorem edge_one (r : ℕ) (S : Finset Site) (x y : Site) : 1 ≤ edge r S x y :=
  (proximity_one ..).trans (le_max_right ..)

theorem product_one (r : ℕ) (S : Finset Site) (x y : Site) : 1 ≤ product r S x y :=
  one_le_mul_of_one_le_of_one_le (edge_one ..) (edge_one ..)

theorem kernel_nonneg (ν : ℝ) (r : ℕ) (S : Finset Site) (x y : Site) :
    0 ≤ kernel ν r S x y :=
  mul_nonneg (Real.rpow_nonneg (proximity_pos ..).le _)
    (Real.rpow_nonneg (zero_le_one.trans (product_one ..)) _)

theorem kernel_symm (ν : ℝ) (r : ℕ) (S : Finset Site) (x y : Site) :
    kernel ν r S x y = kernel ν r S y x := by
  rw [kernel,kernel,proximity_symm r x y,product,product,mul_comm (edge r S x y)]

theorem kernel_power (h : 1/2 ≤ ν) (r : ℕ) (S : Finset Site) (x y : Site) :
    kernel ν r S x y ^ exponent ν =
      proximity r x y ^ (3/2*((4*ν+3)/7)) * product r S x y ^ ((4*ν+3)/7) := by
  have hp : 0 < ν := by linarith only [h]
  have hd := proximity_pos r x y
  have hf := zero_lt_one.trans_le (product_one r S x y)
  rw [kernel,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hd.le,← Real.rpow_mul hf.le,exponent]
  rw [show 12*ν/7*((ν+3/4)/(2*ν)) = 3/2*((4*ν+3)/7) by field_simp; ring,
    show 8*ν/7*((ν+3/4)/(2*ν)) = (4*ν+3)/7 by field_simp; ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
