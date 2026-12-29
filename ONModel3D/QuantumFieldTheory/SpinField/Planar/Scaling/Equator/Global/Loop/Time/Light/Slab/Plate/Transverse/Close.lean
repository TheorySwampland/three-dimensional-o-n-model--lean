module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Spectrum.Trace

/-! # Close a path with its reflection about its two endpoints -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The Hilbert–Schmidt square of an open path is its closed reflected weight. -/
theorem trace_openPath_reflect (K : Matrix I I ℂ) (hK : K.IsHermitian) (h : ℕ)
    [NeZero (2*h)] (f : (Fin (h+1) → I) → ℂ) :
    Matrix.trace (openPath K h f * (openPath K h f)ᴴ) =
      ∑ x : ZMod (2*h) → I, (∏ t, K (x t) (x (t+1))) *
        (f (fun k => x k.val) * star (f (fun k => x (-(k.val : ZMod (2*h)))))) := by
  rw [openPath_adjoint K hK h, openPath_mul, ← openPath_cast K (two_mul h), trace_openPath]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply congrArg ((∏ t, K (x t) (x (t+1))) * ·)
  apply congrArg (f (fun k => x k.val) * ·)
  apply congrArg (star ∘ f)
  funext k
  change x (↑(h+(Fin.rev k).val) : ZMod (2*h)) = x (-(k.val : ZMod (2*h)))
  apply congrArg x
  have hk := k.isLt
  have he : h+(Fin.rev k).val+k.val = 2*h := by rw [Fin.val_rev]; omega
  have hz : (↑(h+(Fin.rev k).val) : ZMod (2*h)) + k.val = 0 := by
    rw [← Nat.cast_add, he, ZMod.natCast_self]
  simpa only [zero_sub] using eq_sub_of_add_eq hz

/-- The reflected closed weight bounds the square of the operator norm. -/
theorem norm_openPath_reflect (K : Matrix I I ℂ) (hK : K.IsHermitian) (h : ℕ)
    [NeZero (2*h)] (f : (Fin (h+1) → I) → ℂ) :
    ‖openPath K h f‖^2 ≤
      ‖∑ x : ZMod (2*h) → I, (∏ t, K (x t) (x (t+1))) *
        (f (fun k => x k.val) * star (f (fun k => x (-(k.val : ZMod (2*h))))))‖ := by
  let V := openPath K h f
  rw [← trace_openPath_reflect K hK h f]
  have hb := (Spectrum.trace_pow_lower (posSemidef_self_mul_conjTranspose V)
    (m := 1) Nat.one_pos)
  rw [pow_one, pow_one] at hb
  have hn : ‖V * Vᴴ‖ = ‖V‖^2 := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, pow_two] using
      Matrix.l2_opNorm_conjTranspose_mul_self (Vᴴ)
  exact (hn.symm.le.trans hb).trans (Complex.re_le_norm _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
