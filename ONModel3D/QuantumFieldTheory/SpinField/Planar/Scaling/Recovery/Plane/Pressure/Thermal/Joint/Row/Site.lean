module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Column.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Tactic.Ring

/-! Unroll the site factors of one physical column, keeping the bonds at its outgoing edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance.Heat.Board (Double)
open Balance.Joint
open NonGaussian (betaChi)

def localWeight (n : ℕ) {m y : ℕ+} (x : Flat.Layer n m y) (p : Flat.Section m y) : ℝ :=
  (Fintype.card (Angular.Bits n) : ℝ)⁻¹ * Double.bond n (x p) (x (p+(1,0))) *
    Double.bond n (x p) (x (p+(0,1)))

theorem local_product (n : ℕ) (m y : ℕ+) (x : Flat.Layer n m y) :
    (∏ p, localWeight n x p) = Balance.Heat.Board.Space.flatWeight n m y x := by
  rw [Balance.Heat.Board.Space.flatWeight,pow_two,Cycle.half_mul_half]
  simp only [localWeight,Double.bond,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Flat.Layer,Fintype.card_fun,Nat.cast_pow,inv_pow,mul_assoc]

theorem slice {n : ℕ} {q m y : ℕ+} (x : Flat.Layer n q y)
    (f : Flat.Section m y → Flat.Section q y)
    (g : ZMod y.val → Flat.Section q y)
    (h₀ : ∀ i : ZMod m.val, i ≠ -1 → ∀ z, f (i,z)+(1,0) = f (i+1,z))
    (h₁ : ∀ z, f (-1,z)+(1,0) = g z)
    (hv : ∀ p, f p + (0,1) = f (p+(0,1))) :
    (∏ p, localWeight n x (f p)) =
      Column.Layer.weight n m y (x ∘ f) * ∏ z, Double.bond n (x (f (-1,z))) (x (g z)) := by
  have he : (∏ p, Double.bond n (x (f p)) (x (f p+(1,0)))) =
      (∏ i ∈ (Finset.univ.erase (-1) : Finset (ZMod m.val)), ∏ z,
        Double.bond n (x (f (i,z))) (x (f (i+1,z)))) *
      ∏ z, Double.bond n (x (f (-1,z))) (x (g z)) := by
    rw [Fintype.prod_prod_type,← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (-1))]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      simp only [h₀ i (Finset.mem_erase.mp hi).1]
    · simp only [h₁]
  simp only [localWeight,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,he,hv]
  rw [Column.Layer.weight_eq_product]
  simp only [Flat.Layer,Fintype.card_fun,Nat.cast_pow,inv_pow,Double.bond,Function.comp_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
