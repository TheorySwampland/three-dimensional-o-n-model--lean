module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reservoir.Bound

/-! Restriction preserves the vacuum coefficient and commutes with
any vacuum-preserving motion that fixes both algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Quarter (Pairs)
variable {U : Motion H}

theorem vacuum (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) : restrict hi r t u v Ω = Ω := by
  refine (read hi r t u v Ω).unique fun Y hy => ?_
  rw [← inner_conj_symm,← Quarter.vacuum_pair u v (hi hy),
    Quarter.vacuum_pair r t hy,inner_conj_symm]

theorem moved (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (hd : conjugate U D = D) (hu : U Ω = Ω) (x : H) :
    restrict hi r t u v (U x) = U (restrict hi r t u v x) := by
  refine (read hi r t u v _).unique fun Y hY => ?_
  let X := U.conjStarAlgEquiv.symm Y
  have hx : X ∈ D := mem_conjugate.mp (show Y ∈ conjugate U D from hd.symm ▸ hY)
  have he : U.conjStarAlgEquiv X = Y := U.conjStarAlgEquiv.apply_symm_apply _
  rw [← he,← Scalar.test_move r t r t hd hu hx,← Scalar.test_move u v u v hb hu (hi hx),
    U.inner_map_map,U.inner_map_map]
  exact read hi r t u v x X hx

theorem center (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hb : conjugate U B = B) (hd : conjugate U D = D) (hu : U Ω = Ω) (x : H) :
    restrict hi r t u v (Scalar.center Ω U x) = Scalar.center Ω U (restrict hi r t u v x) := by
  have he := read hi r t u v x 1 (one_mem _)
  rw [Scalar.test_one,Scalar.test_one] at he
  have ha : ⟪Ω,x⟫_ℂ = ⟪Ω,restrict hi r t u v x⟫_ℂ := by
    rw [← inner_conj_symm,he,inner_conj_symm]
  rw [Scalar.center_apply,Scalar.center_apply,map_sub,map_smul,map_add,
    moved hi r t u v hb hd hu,map_smul,vacuum,ha]

theorem weight (h : Pairs u v x a 1) (hx : ‖x‖ = 1) : ⟪Ω,a⟫_ℂ = 1 := by
  have ht := h 1 (one_mem B)
  rw [expect_apply,one_apply_eq_self,inner_self_eq_norm_sq_to_K,hx,Scalar.test_one] at ht
  simpa using ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
