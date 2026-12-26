module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! The probe readings are linear before any sign or separation
assumptions are imposed. This includes the subtraction in the
two-site price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading)

def baseMap : Reading →ₗ[ℝ] ℝ where
  toFun F := F [] []
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem baseMap_apply (F : Reading) : baseMap F = F [] [] := rfl

def pairMap (G : ℝ) (i j : Site) : Reading →ₗ[ℝ] ℝ where
  toFun F := pair G F i j
  map_add' F H := by
    simp only [pair, dipole, Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' t F := by
    simp only [pair, dipole, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

@[simp] theorem pairMap_apply (G : ℝ) (i j : Site) (F : Reading) :
    pairMap G i j F = pair G F i j := rfl

def tripleMap (i j k : Site) : Reading →ₗ[ℝ] ℝ where
  toFun F := triple F i j k
  map_add' F H := by
    simp only [triple, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' t F := by
    simp only [triple, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

@[simp] theorem tripleMap_apply (i j k : Site) (F : Reading) :
    tripleMap i j k F = triple F i j k := rfl

def readMap (W : Peak.Windows) (n : ℕ) : Reading →ₗ[ℝ] ℝ where
  toFun := read W n
  map_add' F H := by
    simp only [read, mark, Pi.add_apply, Finset.sum_add_distrib, Ring.avg_add]
  map_smul' t F := by
    simp only [read, mark, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_sum, Ring.avg_const_mul]

@[simp] theorem readMap_apply (W : Peak.Windows) (n : ℕ) (F : Reading) :
    readMap W n F = read W n F := rfl

def applyMap (W : Peak.Windows) (n : ℕ) : Reading →ₗ[ℝ] Reading where
  toFun := apply W n
  map_add' F H := by
    funext P N
    simp only [apply, mark, Pi.add_apply, Finset.sum_add_distrib, Ring.avg_add]
  map_smul' t F := by
    funext P N
    simp only [apply, mark, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_sum, Ring.avg_const_mul]

@[simp] theorem applyMap_apply (W : Peak.Windows) (n : ℕ) (F : Reading) :
    applyMap W n F = apply W n F := rfl

def priceMap (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (η K : ℝ) : Reading →ₗ[ℝ] ℝ where
  toFun := price W n G η K
  map_add' F H := by
    simp only [price, ← pairMap_apply, ← tripleMap_apply, map_add, Finset.sum_add_distrib]
    ring
  map_smul' t F := by
    simp only [price, ← pairMap_apply, ← tripleMap_apply, map_smul, RingHom.id_apply,
      smul_eq_mul, ← Finset.mul_sum]
    ring

@[simp] theorem priceMap_apply (W : Peak.Windows) (n : ℕ) (G : Site → Site → ℝ) (η K : ℝ)
    (F : Reading) : priceMap W n G η K F = price W n G η K F := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
