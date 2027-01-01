module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Monotone

/-! The same comparison applies to centered signed preparations.
The containing algebra need not be a disk. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self quarter)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} {U : Motion H} {Y : H →L[ℂ] H}

noncomputable def density (U : Motion H) (Y : H →L[ℂ] H) :=
  ((2:ℝ)⁻¹) • (star Y * Y + star (U.conjStarAlgEquiv Y) * U.conjStarAlgEquiv Y) - 1

theorem form (u : Cyclic M Ω) (v : Cyclic M.commutant Ω) (w : Cyclic M.commutant.commutant Ω)
    (hy : Y ∈ M.commutant) (hu : conjugate U M = M) :
    density U Y ∈ M.commutant ∧ star (density U Y) = density U Y ∧
      Quarter.test v w (density U Y) (π/2) = Gap.average u v U Y := by
  let X : self M.commutant := ⟨star Y * Y,mul_mem (star_mem hy) hy,by simp⟩
  have hz := signed hy hu
  let Z : self M.commutant := ⟨_,mul_mem (star_mem hz) hz,by simp⟩
  let I : self M.commutant := ⟨1,one_mem _,star_one _⟩
  let A := (2:ℝ)⁻¹ • (X+Z) - I
  refine ⟨A.property.1,A.property.2,?_⟩
  change Row.quarter v w ((2:ℝ)⁻¹ • (X+Z) - I) = _
  have he : Row.quarter v w I = Ω := Scalar.test_one v w
  rw [map_sub,map_smul,map_add,he,← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  rfl

theorem average_le (h : M ≤ N) (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (r : Cyclic N Ω) (t : Cyclic N.commutant Ω) (hy : Y ∈ N.commutant)
    (hm : conjugate U M = M) (hn : conjugate U N = N) :
    ‖Gap.average u v U Y‖ ≤ ‖Gap.average r t U Y‖ := by
  have hd : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  have he : Cyclic N.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨ha,hs,h₁⟩ := form r t he hy hn
  rw [← h₁,← (form u v hd (anti h hy) hm).2.2]
  exact monotone (anti h) t he v hd ha hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
