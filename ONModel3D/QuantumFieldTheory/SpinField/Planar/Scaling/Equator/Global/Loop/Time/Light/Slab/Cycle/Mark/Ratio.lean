module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Basic.Complex.BigOperators

/-! # Unrestricted matrix insertions as a periodic angular average -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

namespace Chess

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem ratio_one (K : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0) (i j : I) :
    ratio K 1 i j = 1 := by
  rw [ratio, one_mul, div_self (hK i j)]

end Chess

namespace Cycle

open StatisticalMechanics
open Cylinder.High (Torus)
open NonGaussian (betaChi)

variable (n : ℕ) (L b d : ℕ+)

/-- All entries of the canonical flat transfer kernel are nonzero. -/
theorem layer_ne_zero (i j : Flat.Layer n b d) : Flat.layer n b d i j ≠ 0 :=
  Kernel.complexTransfer_ne_zero betaChi (Angular.canonical n) _ _ i j

/-- The normalized Gibbs weight supplies the original transfer factors, while
each matrix insertion contributes its ratio to the original step. -/
theorem trace_ratio (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) :
    Matrix.trace (word fun t => X t * Flat.layer n b d) =
      (Flat.Z n L b d : ℂ) *
        Slab.Torus.averageWith Angular.canonical betaChi (Cylinder.High.box L b d) n
          (fun u => ∏ t, Chess.ratio (Flat.layer n b d) (X t) (row u t) (row u (t+1))) := by
  let K := Flat.layer n b d
  let Q := Cylinder.High.box L b d
  let e := Equiv.curry (ZMod L.val) (Flat.Section b d) (Angular.Bits n)
  let g (x : ZMod L.val → Flat.Layer n b d) : ℂ :=
    ∏ t, Chess.ratio K (X t) (x t) (x (t+1))
  let f (u : Torus L b d → Angular.Bits n) : ℂ := g (row u)
  let C : ℝ := (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹
  have hZ : (Flat.Z n L b d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Flat.Z_pos n L b d).ne'
  have hnormalize :
      (Flat.Z n L b d : ℂ) * Slab.Torus.averageWith Angular.canonical betaChi Q n f =
        (C : ℂ) * ∑ u, (Slab.Torus.weightWith Angular.canonical betaChi Q n u : ℂ) * f u := by
    simp only [Slab.Torus.averageWith, Complex.real_smul, Complex.ofReal_inv]
    change (Flat.Z n L b d : ℂ) * ((Flat.Z n L b d : ℂ)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
    simp only [C, Complex.ofReal_inv]
  have hpath (u : Torus L b d → Angular.Bits n) :
      (∏ t, K (row u t) (row u (t+1))) =
        ((C * Slab.Torus.weightWith Angular.canonical betaChi Q n u : ℝ) : ℂ) := by
    change (∏ t, ((Kernel.transfer betaChi (Angular.canonical n)
      (fun i : Flat.Section b d => i+(1,0)) (·+(0,1))
      (row u t) (row u (t+1)) : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    rw [transfer_path, ← Fintype.card_congr e, Slab.Torus.weightWith, Flat.bonds betaChi L b d]
    rfl
  have hprod (x : ZMod L.val → Flat.Layer n b d) :
      (∏ t, (X t * K) (x t) (x (t+1))) = (∏ t, K (x t) (x (t+1))) * g x := by
    dsimp only [g]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Chess.ratio, mul_comm, div_mul_cancel₀ _ (layer_ne_zero n b d _ _)]
  change Matrix.trace (word fun t => X t * K) =
    (Flat.Z n L b d : ℂ) * Slab.Torus.averageWith Angular.canonical betaChi Q n f
  rw [trace_word, hnormalize, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change (C : ℂ) * ((Slab.Torus.weightWith Angular.canonical betaChi Q n u : ℂ) * f u) =
    ∏ t, (X t * K) (row u t) (row u (t+1))
  rw [hprod, hpath, Complex.ofReal_mul, mul_assoc]

theorem trace_ratio_div (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) :
    Matrix.trace (word fun t => X t * Flat.layer n b d) / (Flat.Z n L b d : ℂ) =
      Slab.Torus.averageWith Angular.canonical betaChi (Cylinder.High.box L b d) n
        (fun u => ∏ t, Chess.ratio (Flat.layer n b d) (X t) (row u t) (row u (t+1))) := by
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (Flat.Z_pos n L b d).ne')).2
  rw [trace_ratio n L b d X, mul_comm]

/-- At an unmarked layer the relative path weight is one. -/
theorem ratio_unmarked (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    {t : ZMod L.val} (ht : X t = 1) (i j : Flat.Layer n b d) :
    Chess.ratio (Flat.layer n b d) (X t) i j = 1 := by
  rw [ht, Chess.ratio_one _ (layer_ne_zero n b d)]

end Cycle

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
