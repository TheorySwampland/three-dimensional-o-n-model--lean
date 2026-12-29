module

public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Local conjugation from a commuting exterior factor and an interior factor. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem conjugate_mem {v : Motion H} {B : VonNeumannAlgebra H}
    (hv : v.toLinearIsometry.toContinuousLinearMap ∈ B) : conjugate v B ≤ B := by
  intro X hX
  let Y := v.conjStarAlgEquiv.symm X
  let U := v.toLinearIsometry.toContinuousLinearMap
  have hy : Y ∈ B := mem_conjugate.mp hX
  have he : v.conjStarAlgEquiv Y = U * Y * star U := by
    rw [show star U = (v.symm : H →L[ℂ] H) from v.adjoint_eq_symm]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [← v.conjStarAlgEquiv.apply_symm_apply X]
  exact he.symm ▸ mul_mem (mul_mem hv hy) (star_mem hv)

private theorem conjugate_central {w : Motion H} {A : VonNeumannAlgebra H}
    (hw : w.toLinearIsometry.toContinuousLinearMap ∈ A.commutant) : conjugate w A ≤ A := by
  intro X hX
  let Y := w.conjStarAlgEquiv.symm X
  have hy : Y ∈ A := mem_conjugate.mp hX
  have he : w.conjStarAlgEquiv Y = Y := by
    refine ContinuousLinearMap.ext fun x => ?_
    have hcomm := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hw Y hy) (w.symm x)
    change Y (w (w.symm x)) = w (Y (w.symm x)) at hcomm
    rw [w.apply_symm_apply] at hcomm
    exact hcomm.symm
  exact (he.symm.trans (w.conjStarAlgEquiv.apply_symm_apply X)) ▸ hy

/-- The commuting factor drops out and the remaining conjugation stays in the larger algebra. -/
theorem localized {u v w : Motion H} {A B : VonNeumannAlgebra H} (he : u = v*w)
    (hA : A ≤ B) (hv : v.toLinearIsometry.toContinuousLinearMap ∈ B)
    (hw : w.toLinearIsometry.toContinuousLinearMap ∈ A.commutant) : conjugate u A ≤ B := by
  rw [he, conjugate_mul]
  exact (conjugate_mono v ((conjugate_central hw).trans hA)).trans (conjugate_mem hv)

/-- Moving the second algebra by the inverse is equivalent to moving the first algebra. -/
theorem reversed {u : Motion H} {A B : VonNeumannAlgebra H}
    (h : conjugate u⁻¹ B ≤ A.commutant) : conjugate u A ≤ B.commutant := by
  have hb := conjugate_le.mp h
  rw [inv_inv, ← conjugate_commutant] at hb
  intro a ha
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb'
  exact (VonNeumannAlgebra.mem_commutant_iff.mp (hb hb') a ha).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
