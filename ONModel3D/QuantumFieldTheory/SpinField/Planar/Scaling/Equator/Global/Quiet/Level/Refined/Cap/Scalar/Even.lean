module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Angles

/-! On the first quadrant the magnetic wave and its spin reverse
both allow a full quarter turn. This is a one-leg identity,
so it needs no representation of products of exterior sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set MeasureTheory
open Planar.Recovery.Plane (space vacuum)
open Level.Even.Sign (antipode)
open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {c : ℝ} (k : Keeps Q antipode)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {Ω : H}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {A : H →L[ℂ] H}

def part (z : space Q) : space Q :=
  (2:ℂ)⁻¹ • (z + k.act z) - ⟪Planar.Recovery.Plane.vacuum Q,z⟫_ℂ • Planar.Recovery.Plane.vacuum Q

omit [CompleteSpace H] in
theorem part_map (U : Motion H) (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω)
    {z : space Q} (hu : U (j z) = j (k.act z)) : center Ω U (j z) = j (part k z) := by
  rw [center_apply,hu,← hj,j.inner_map_map,part,map_sub,map_smul,map_add,map_smul]

theorem quarter (a : Test Q c) (he : AngleReach j (standard h h') ht)
    (ha : A ∈ M) (hg : a.Good (π/2)) :
    ⟪Quarter.test h h' A (π/2),j a.wave⟫_ℂ = ⟪star A Ω,j (a.turn ht hg).wave⟫_ℂ :=
  Reach.symmetric (U := fun t => (unitary (standard h h') t).toLinearIsometry)
    (half_pos pi_pos) (Gap.reaches h h' ha)
    (a.reach ht hg ⟨half_pos pi_pos,half_lt_self pi_pos⟩ he)

theorem constant (a : Test Q c) (he : AngleReach j (standard h h') ht)
    (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω) (hg : a.Good (π/2)) :
    ⟪Planar.Recovery.Plane.vacuum Q,a.wave⟫_ℂ = ⟪Planar.Recovery.Plane.vacuum Q,(a.turn ht hg).wave⟫_ℂ := by
  have hz := quarter a he (one_mem M) hg
  rwa [test_one,star_one,one_apply_eq_self,← hj,j.inner_map_map,j.inner_map_map] at hz

theorem part_quarter (a : Test Q c) (he : AngleReach j (standard h h') ht)
    (hj : j (Planar.Recovery.Plane.vacuum Q) = Ω) (ha : A ∈ M) (hg : a.Good (π/2)) :
    ⟪Quarter.test h h' A (π/2),j (part k a.wave)⟫_ℂ =
    ⟪star A Ω,j (part k (a.turn ht hg).wave)⟫_ℂ := by
  have hn := quarter (a.reverse k) he ha hg
  have hv : ⟪Quarter.test h h' A (π/2),Ω⟫_ℂ = ⟪star A Ω,Ω⟫_ℂ := by
    rw [← Quarter.vacuum_pair h h' ha,UniqueCFT.Entropy.PulseWord.Algebra.expect_apply,
      ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint]
  rw [part,part,← Test.reverse_wave,← Test.reverse_wave]
  simp only [map_sub,map_add,map_smul,inner_sub_right,inner_smul_right,inner_add_right,
    quarter a he ha hg,hn,hj,hv,constant a he hj hg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
