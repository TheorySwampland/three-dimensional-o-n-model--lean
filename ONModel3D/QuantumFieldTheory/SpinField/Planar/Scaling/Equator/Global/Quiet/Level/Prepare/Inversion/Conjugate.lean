module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Prepared
public import UniqueCFT.Geometry.Wedge.Conjugate

/-! Pull a preparation estimate back along a unitary fixing the vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω x y : H} {A : ℝ}

theorem Prepares.transport (u : Motion H) (hΩ : u Ω = Ω)
    (hM : conjugate u M = N) (he : u x = y) (h : Prepares N Ω y A) :
    Prepares M Ω x A := by
  intro k hk
  obtain ⟨B,hB,hb,hh⟩ := h k hk
  let Y := u.conjStarAlgEquiv.symm B
  have hY : Y ∈ M.commutant := by
    refine mem_conjugate.mp ?_
    rw [← conjugate_commutant,hM]
    exact hB
  have hu (v : H) : u (Y v) = B (u v) := u.apply_symm_apply _
  refine ⟨Y,hY,?_,?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v => ?_
    rw [← u.norm_map,hu]
    exact (B.le_of_opNorm_le hb _).trans_eq (by rw [u.norm_map])
  rw [← u.norm_map,map_sub,hu,hΩ,he]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
