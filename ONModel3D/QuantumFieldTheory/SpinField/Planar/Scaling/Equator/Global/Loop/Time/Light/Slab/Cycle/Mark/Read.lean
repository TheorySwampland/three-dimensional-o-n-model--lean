module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Basic.Complex.BigOperators

/-! # A marked flat transfer trace as a torus expectation -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

namespace Kernel

open scoped Classical

/-- Every entry is strictly positive before embedding the transfer matrix into the complex numbers. -/
theorem complexTransfer_ne_zero {B σ : Type*} [Fintype B] [Fintype σ]
    (β : ℝ) (S : σ → Spin 2) (a b : B → B) (x y : B → σ) :
    complexTransfer β S a b x y ≠ 0 := by
  let : Nonempty (B → σ) := ⟨x⟩
  have hc : (0 : ℝ) < Fintype.card (B → σ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh (u : B → σ) : 0 < half β S a b u :=
    Finset.prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hv : 0 < vertical β S x y := Finset.prod_pos fun _ _ => Real.exp_pos _
  change ((transfer β S a b x y : ℝ) : ℂ) ≠ 0
  exact Complex.ofReal_ne_zero.mpr
    (mul_pos (inv_pos.mpr hc) (mul_pos (mul_pos (hh x) hv) (hh y))).ne'

end Kernel

namespace Cycle

open StatisticalMechanics
open Cylinder.High (Torus)

/-- The angular configuration of one horizontal slice. -/
def row {L b d : ℕ+} {σ : Type*} (u : Torus L b d → σ)
    (t : ZMod L.val) (i : Flat.Section b d) : σ :=
  u (t,i)

variable (F : ∀ n, Angular.Bits n → Spin 2) (β : ℝ) (n : ℕ) (L b d : ℕ+)

/-- Inserting a row-sparse matrix at each slice multiplies the flat partition
function by the normalized average of the corresponding path ratios. -/
theorem trace_read
    (X : ZMod L.val → Matrix (Flat.Section b d → Angular.Bits n) (Flat.Section b d → Angular.Bits n) ℂ)
    (run : ZMod L.val → (Flat.Section b d → Angular.Bits n) → Flat.Section b d → Angular.Bits n)
    (value : ZMod L.val → (Flat.Section b d → Angular.Bits n) → ℂ)
    (hX : ∀ t i j, X t i j = if run t i = j then value t i else 0) :
    let K := Kernel.complexTransfer β (F n) (fun i : Flat.Section b d => i+(1,0)) (·+(0,1))
    let Q := Cylinder.High.box L b d
    Matrix.trace (word fun t => X t * K) =
      (Slab.Torus.partitionWith F β Q n : ℂ) *
        Slab.Torus.averageWith F β Q n (fun u =>
          ∏ t, value t (row u t) *
            (K (run t (row u t)) (row u (t+1)) / K (row u t) (row u (t+1)))) := by
  let K := Kernel.complexTransfer β (F n) (fun i : Flat.Section b d => i+(1,0)) (·+(0,1))
  let Q := Cylinder.High.box L b d
  let e := Equiv.curry (ZMod L.val) (Flat.Section b d) (Angular.Bits n)
  let g (x : ZMod L.val → Flat.Section b d → Angular.Bits n) : ℂ :=
    ∏ t, value t (x t) * (K (run t (x t)) (x (t+1)) / K (x t) (x (t+1)))
  let f (u : Torus L b d → Angular.Bits n) : ℂ := g (row u)
  let Z := Slab.Torus.partitionWith F β Q n
  let C : ℝ := (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹
  have hK : ∀ i j, K i j ≠ 0 := Kernel.complexTransfer_ne_zero β (F n) _ _
  have hZ : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Slab.Torus.partitionWith_pos F β Q n).ne'
  have hnormalize : (Z : ℂ) * Slab.Torus.averageWith F β Q n f =
      (C : ℂ) * ∑ u, (Slab.Torus.weightWith F β Q n u : ℂ) * f u := by
    simp only [Slab.Torus.averageWith, Complex.real_smul, Complex.ofReal_inv]
    change (Z : ℂ) * ((Z : ℂ)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
    simp only [C, Complex.ofReal_inv]
  have hpath (u : Torus L b d → Angular.Bits n) :
      (∏ t, K (row u t) (row u (t+1))) =
        ((C * Slab.Torus.weightWith F β Q n u : ℝ) : ℂ) := by
    change (∏ t, ((Kernel.transfer β (F n) (fun i : Flat.Section b d => i+(1,0)) (·+(0,1))
      (row u t) (row u (t+1)) : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    rw [transfer_path, ← Fintype.card_congr e, Slab.Torus.weightWith, Flat.bonds β L b d]
    rfl
  change Matrix.trace (word fun t => X t * K) = (Z : ℂ) * Slab.Torus.averageWith F β Q n f
  rw [trace_entry X K run value hX hK, hnormalize, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change (C : ℂ) * ((Slab.Torus.weightWith F β Q n u : ℂ) * f u) =
    (∏ t, K (row u t) (row u (t+1))) * f u
  rw [hpath, Complex.ofReal_mul, mul_assoc]

end Cycle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
