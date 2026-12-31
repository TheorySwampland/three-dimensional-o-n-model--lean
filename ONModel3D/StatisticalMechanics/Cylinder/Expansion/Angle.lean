module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Definition
import Mathlib.Tactic

/-! Write each cyclic cosine using an arbitrary integral frequency and
the closest lift of the displacement, including the midpoint of an even cycle. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open Shape (Frequency Box residue)
open Stiffness.Slab (lift)
open FixedCenter.Large.Spectrum (wind cosine cosineSymbol)

theorem cosine_lift {n : ℕ} [NeZero n] (k : ℤ) (x : ZMod n) :
    cosine (k : ZMod n) x = Real.cos (2 * Real.pi / n * k * (x.valMinAbs : ℝ)) := by
  have he : ((k * x.valMinAbs : ℤ) : ZMod n) = (k : ZMod n) * x := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs]
  have hf : 2 * Real.pi * Complex.I * ((k * x.valMinAbs : ℤ) : ℂ) / n =
      ((2 * Real.pi / n * k * (x.valMinAbs : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [cosine, wind, ← he, ZMod.stdAddChar_coe, hf, Complex.exp_ofReal_mul_I_re]

theorem symbol (L : ℕ+) (M : ℕ) [NeZero M] (k : Frequency) (K : Box L M → ℝ) :
    cosineSymbol K (residue L M k) = ∑ x, K x * ∏ i, Real.cos (angle L M k x i) := by
  refine Finset.sum_congr rfl fun x _ => congrArg (K x * ·) ?_
  have he : 2 * Real.pi / ((M : ℝ) * L.val) * k.1 =
      2 * Real.pi / L.val * ((k.1 : ℝ) / M) := by
    ring
  simp [Fin.prod_univ_succ, angle, mode, lift, residue, cosine_lift, he]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
