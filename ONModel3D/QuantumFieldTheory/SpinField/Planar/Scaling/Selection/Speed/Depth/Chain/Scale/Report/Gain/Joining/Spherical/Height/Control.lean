module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Contract

/-! Amplify the marked remainder at an arbitrary real height. Both finite lifts project exactly onto the same low band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Height

open Network.Flow Network.Eliminate
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)
open Coordinate (synth read dual chart)
open scoped Ring

variable {p B L : ℝ} {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ p)]
    (s : Letter.Packet.Field.Radial.System Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {f y : low Q Δ p →L[ℝ] space Q Δ}

theorem projection (hf : (low Q Δ p).orthogonalProjectionOnto.comp f = 1) :
    (low Q Δ p).orthogonalProjectionOnto.comp (synth e f) = (chart e).symm.toContinuousLinearMap := by
  rw [Coordinate.synth,← ContinuousLinearMap.comp_assoc,hf]
  rfl

theorem restriction (hy : (low Q Δ p).orthogonalProjectionOnto.comp y = 1) :
    (read e (adjoint y)).comp (low Q Δ p).subtypeL = (chart e).toContinuousLinearMap := by
  have he := congrArg (fun T : low Q Δ p →L[ℝ] low Q Δ p => adjoint T) hy
  change adjoint ((low Q Δ p).orthogonalProjectionOnto.comp y) = adjoint (1 : _ →L[ℝ] _) at he
  rw [← (low Q Δ p).adjoint_subtypeL,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,ContinuousLinearMap.adjoint_one] at he
  rw [Coordinate.read,ContinuousLinearMap.comp_assoc,he]
  rfl

theorem bijective (hf : (low Q Δ p).orthogonalProjectionOnto.comp f = 1)
    (hy : (low Q Δ p).orthogonalProjectionOnto.comp y = 1) :
    Function.Bijective ((low Q Δ p).orthogonalProjectionOnto.comp (synth e f)) ∧
      Function.Bijective ((read e (adjoint y)).comp (low Q Δ p).subtypeL) := by
  rw [projection e hf,restriction e hy]
  exact ⟨(chart e).symm.bijective,(chart e).bijective⟩

include s in
theorem control (hp : 0 ≤ p) (hB : 1 < B) (hL : 0 ≤ L) (hβ : 36*L ≤ B^p)
    (h₀ : (low Q Δ p).orthogonalProjectionOnto.comp f = 1)
    (hf : ‖f - (low Q Δ p).subtypeL‖ ≤ 1)
    (hy : ‖y - (low Q Δ p).subtypeL‖ ≤ min (1/8) (B^p)⁻¹) :
    Network.Flow.Control (radial (normalizedKernel Q) Δ B) (synth e f) (read e (adjoint y))
      (dual e f (adjoint y)) L := by
  have hb := zero_lt_one.trans hB
  have ht : Insertion.Radial.UnitRadius B⁻¹ :=
    ⟨inv_pos.mpr hb,inv_le_one_of_one_le₀ hB.le⟩
  obtain ⟨he,hg⟩ := dual_bound hy ((min_le_left _ _).trans (by norm_num : (1:ℝ)/8 ≤ 1))
  have hm := (Network.Eliminate.gram h₀ (column_bound hf) (he.trans (min_le_left _ _))).trans
    (by norm_num : (1:ℝ)/4 ≤ 1/2)
  have hu := (invert hm).1
  refine ⟨Insertion.Radial.flow_symm s.geometry.conformal s.geometry.bounded ht,
    Coordinate.left e _ _ hu,Coordinate.right e _ _ hu,?_⟩
  rw [Coordinate.remainder]
  have h₁ := one_step s hp ht (column_bound hf) hg (he.trans (min_le_right _ _)) hm
  rw [Real.inv_rpow hb.le] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ hL).trans ?_
  have hw := Real.rpow_pos_of_pos hb p
  calc
    _ = 18*L / B^p := by rw [div_eq_mul_inv]; ring
    _ ≤ 1/2 := (div_le_iff₀ hw).mpr (by linarith only [hβ])

end Height

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
