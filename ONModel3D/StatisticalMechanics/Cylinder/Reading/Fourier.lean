module

public import ONModel3D.StatisticalMechanics.Cylinder.Reading.Action
import Mathlib.Tactic

/-! Exact change of the Fourier pair under the inverse seam transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading

open Filter
open Direction (column north layerMean)
open Restriction (H)
open Mehler (Label)
open Vacuum (orthogonal)
open scoped Topology Matrix

variable {N L : ℕ+} {S : Finset Label}

theorem combined_symm (u : GroupO N) (y : Square L) (v : Layer N L) :
    (Copy.combined u y).symm v = Vacuum.turn L u (Copy.translate N (-y) v) := by
  apply (Copy.combined u y).injective
  rw [Homeomorph.apply_symm_apply, Copy.combined_apply, ← Spectral.turn_mul,
    inv_mul_cancel, Spectral.turn_one, ← Copy.translate_add, add_neg_cancel, Copy.translate_zero]

theorem sum_combined (u : GroupO N) (y : Square L) (v : Layer N L) (f : Square L → ℝ) :
    ∑ p, f p • (((Copy.combined u y).symm v) p).val =
      ∑ p, f (y+p) • orthogonal u (v p).val := by
  rw [combined_symm]
  symm
  exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun p => by
    simp only [Equiv.coe_addLeft, Vacuum.turn_apply, Copy.translate_apply]
    rw [add_comm y p, add_neg_cancel_right]

theorem mode_combined (A : ℝ) (k : Label) (u : GroupO N) (y : Square L) (v : Layer N L) :
    mode A k ((Copy.combined u y).symm v) =
      twist u (Fock.translation y k.val.val) (mode A k v) := by
  simp only [mode, twist, sum_combined, Fock.translation, AddChar.map_add_eq_mul,
    Complex.mul_re, Complex.mul_im, sub_smul, add_smul, mul_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.smul_sum, map_smul, map_sum]
  congr 1 <;> module

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Reading
end
