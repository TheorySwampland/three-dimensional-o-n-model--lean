module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Transfer
import Mathlib.Basic.Complex.BigOperators

/-! The exact thermal trace is the normalized product of one-step ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Cycle

open StatisticalMechanics
open Cylinder.High (Torus)
open Equator.Loop.Time.Light.Slab
open Equator.Loop.Time.Light.Slab.Cycle
open Equator.Loop.Time.Light.Slab.Cycle renaming row → spinRow

variable (β : Length.Band)
variable (n : ℕ) (L b d : ℕ+)

/-- All entries of the canonical flat transfer kernel are nonzero. -/
theorem layer_ne_zero (i j : Flat.Layer n b d) : Strip.Flat.layer β n b d i j ≠ 0 :=
  Kernel.complexTransfer_ne_zero (β : ℝ) (Angular.canonical n) _ _ i j

/-- The normalized Gibbs weight supplies the original transfer factors, while
each matrix insertion contributes its ratio to the original step. -/
theorem trace_ratio (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) :
    Matrix.trace (word fun t => X t * Strip.Flat.layer β n b d) =
      (Strip.Flat.Z β n L b d : ℂ) *
        Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
          (fun u => ∏ t, Chess.ratio (Strip.Flat.layer β n b d) (X t) (spinRow u t) (spinRow u (t+1))) := by
  let K := Strip.Flat.layer β n b d
  let Q := Cylinder.High.box L b d
  let e := Equiv.curry (ZMod L.val) (Flat.Section b d) (Angular.Bits n)
  let g (x : ZMod L.val → Flat.Layer n b d) : ℂ :=
    ∏ t, Chess.ratio K (X t) (x t) (x (t+1))
  let f (u : Torus L b d → Angular.Bits n) : ℂ := g (spinRow u)
  let C : ℝ := (Fintype.card (Torus L b d → Angular.Bits n) : ℝ)⁻¹
  have hZ : (Strip.Flat.Z β n L b d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Strip.Flat.Z_pos β n L b d).ne'
  have hnormalize :
      (Strip.Flat.Z β n L b d : ℂ) * Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) Q n f =
        (C : ℂ) * ∑ u, (Equator.Loop.Time.Light.Slab.Torus.weightWith Angular.canonical (β : ℝ) Q n u : ℂ) * f u := by
    simp only [Equator.Loop.Time.Light.Slab.Torus.averageWith, Complex.real_smul, Complex.ofReal_inv]
    change (Strip.Flat.Z β n L b d : ℂ) * ((Strip.Flat.Z β n L b d : ℂ)⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
    simp only [C, Complex.ofReal_inv]
  have hpath (u : Torus L b d → Angular.Bits n) :
      (∏ t, K (spinRow u t) (spinRow u (t+1))) =
        ((C * Equator.Loop.Time.Light.Slab.Torus.weightWith Angular.canonical (β : ℝ) Q n u : ℝ) : ℂ) := by
    change (∏ t, ((Kernel.transfer (β : ℝ) (Angular.canonical n)
      (fun i : Flat.Section b d => i+(1,0)) (·+(0,1))
      (spinRow u t) (spinRow u (t+1)) : ℝ) : ℂ)) = _
    rw [← Complex.ofReal_prod]
    apply congrArg Complex.ofReal
    rw [transfer_path, ← Fintype.card_congr e, Equator.Loop.Time.Light.Slab.Torus.weightWith, Equator.Loop.Time.Light.Slab.Flat.bonds (β : ℝ) L b d]
    rfl
  have hprod (x : ZMod L.val → Flat.Layer n b d) :
      (∏ t, (X t * K) (x t) (x (t+1))) = (∏ t, K (x t) (x (t+1))) * g x := by
    dsimp only [g]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Chess.ratio, mul_comm, div_mul_cancel₀ _ (layer_ne_zero β n b d _ _)]
  change Matrix.trace (word fun t => X t * K) =
    (Strip.Flat.Z β n L b d : ℂ) * Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) Q n f
  rw [trace_word, hnormalize, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun u => ?_
  change (C : ℂ) * ((Equator.Loop.Time.Light.Slab.Torus.weightWith Angular.canonical (β : ℝ) Q n u : ℂ) * f u) =
    ∏ t, (X t * K) (spinRow u t) (spinRow u (t+1))
  rw [hprod, hpath, Complex.ofReal_mul, mul_assoc]

theorem trace_ratio_div (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ) :
    Matrix.trace (word fun t => X t * Strip.Flat.layer β n b d) / (Strip.Flat.Z β n L b d : ℂ) =
      Equator.Loop.Time.Light.Slab.Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L b d) n
        (fun u => ∏ t, Chess.ratio (Strip.Flat.layer β n b d) (X t) (spinRow u t) (spinRow u (t+1))) := by
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (Strip.Flat.Z_pos β n L b d).ne')).2
  rw [trace_ratio β n L b d X, mul_comm]

/-- At an unmarked layer the relative path weight is one. -/
theorem ratio_unmarked (X : ZMod L.val → Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    {t : ZMod L.val} (ht : X t = 1) (i j : Flat.Layer n b d) :
    Chess.ratio (Strip.Flat.layer β n b d) (X t) i j = 1 := by
  rw [ht, Chess.ratio_one _ (layer_ne_zero β n b d)]

/-- The relative transfer weight of a matrix insertion immediately before step `t`. -/
def mark {n : ℕ} {L b d : ℕ+} (X : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ)
    (u : Torus L b d → Angular.Bits n) (t : ℕ) : ℂ :=
  Chess.ratio (Strip.Flat.layer β n b d) X (spinRow u (t : ZMod L.val)) (spinRow u ((t : ZMod L.val)+1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Cycle
end
