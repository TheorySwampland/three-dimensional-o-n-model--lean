module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Project
import UniqueCFT.Conformal.Modular.Tomita
import UniqueCFT.Analysis.Modular.Complement
import UniqueCFT.Analysis.Modular.Invariant

/-! Every quarter vector from an exterior self-adjoint preparation
is itself an interior quarter test. Use the canonical conjugation
to exchange the two sides. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open Cap.Row (self quarter)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {U : Motion H} {Y : H →L[ℂ] H}
    (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)

theorem dual (w : Cyclic M.commutant.commutant Ω) (X : self M.commutant) :
    ∃ A ∈ M, Quarter.test u v A (π/2) = Row.quarter v w X := by
  let J := modularConjugation (standard u v)
  have hi : X.val ∈ J.image M := by
    rw [show J.image M = M.commutant from conjugation_image u v]
    exact X.property.1
  let Y : self M := ⟨J.push X.val,J.mem_image.mp hi,by rw [← J.push_star,X.property.2]⟩
  have he : Y.val Ω = polar (standard v w) (X.val Ω) := by
    rw [standard_commutant u v w,polar_complement]
    change J.push X.val Ω = J.act (X.val Ω)
    rw [J.push_apply,show J.act Ω = Ω from modularConjugation_vacuum u v]
  have hh := Row.quarter_reach u v Y
  rw [he] at hh
  refine ⟨_,Y.property.1,Scalar.unique
    (V := fun t => (unitary (standard u v) t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos Real.pi_pos) hh
    (Gap.backwards (Row.upper v w X) ?_)⟩
  intro t z
  change motion (standard v w) (-t) z = motion (standard u v) t z
  rw [standard_commutant u v w,motion_complement,neg_neg]

theorem signed (hy : Y ∈ M.commutant) (hu : conjugate U M = M) :
    U.conjStarAlgEquiv Y ∈ M.commutant := by
  have hh : U.conjStarAlgEquiv Y ∈ conjugate U M.commutant :=
    mem_conjugate.mpr (by rw [U.conjStarAlgEquiv.symm_apply_apply]; exact hy)
  rwa [← conjugate_commutant,hu] at hh

theorem average (hy : Y ∈ M.commutant) (hu : conjugate U M = M) :
    ∃ A ∈ M, Quarter.test u v A (π/2) = Gap.average u v U Y := by
  let X : self M.commutant := ⟨star Y * Y,mul_mem (star_mem hy) hy,by simp⟩
  have hz := signed hy hu
  let Z : self M.commutant := ⟨_,mul_mem (star_mem hz) hz,by simp⟩
  let I : self M.commutant := ⟨1,one_mem _,star_one _⟩
  have w : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨A,hA,ha⟩ := dual u v w ((2:ℝ)⁻¹ • (X+Z) - I)
  have he : Row.quarter v w I = Ω := Scalar.test_one v w
  rw [map_sub,map_smul,map_add,he,← Complex.coe_smul,Complex.ofReal_inv,
    Complex.ofReal_ofNat] at ha
  exact ⟨A,hA,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
