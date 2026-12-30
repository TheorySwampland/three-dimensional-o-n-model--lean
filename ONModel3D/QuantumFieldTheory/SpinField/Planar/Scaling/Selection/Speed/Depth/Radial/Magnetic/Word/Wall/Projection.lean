module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Relay

/-! Read a smaller energy band from a larger collection of magnetic
rows. Only the smaller power is needed for the mirror comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row)
open scoped Topology Ring

variable {Q : FieldLaw 2} {Δ q p : ℝ} {B : ℕ}
    [FiniteDimensional ℝ (low Q Δ p)] [FiniteDimensional ℝ (low Q Δ q)]
    {g : space Q Δ →L[ℝ] low Q Δ p}

/-- The observation on the smaller magnetic band. -/
def reduced (q : ℝ) [FiniteDimensional ℝ (low Q Δ q)] (g : space Q Δ →L[ℝ] low Q Δ p) :
    space Q Δ →L[ℝ] low Q Δ q :=
  (low Q Δ q).orthogonalProjectionOnto.comp ((low Q Δ p).subtypeL.comp g)

omit [FiniteDimensional ℝ (low Q Δ p)] in
theorem reduced_zero {x : space Q Δ} (h : g x = 0) : reduced q g x = 0 := by
  simp only [reduced,ContinuousLinearMap.comp_apply,h,map_zero]

theorem reduced_norm (h : q ≤ p) :
    ‖reduced q g - (low Q Δ q).orthogonalProjectionOnto‖ ≤
      ‖g - (low Q Δ p).orthogonalProjectionOnto‖ := by
  let U := low Q Δ q
  let V := low Q Δ p
  have hle : U ≤ V := Stress.Insertion.Radial.band_mono h
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (g - V.orthogonalProjectionOnto)) ?_
  intro x
  change ‖U.orthogonalProjectionOnto (g x).val - U.orthogonalProjectionOnto x‖ ≤ _
  rw [← Submodule.orthogonalProjectionOnto_starProjection_of_le hle x,← map_sub]
  refine (U.norm_orthogonalProjectionOnto_apply_le _).trans ?_
  exact (g - V.orthogonalProjectionOnto).le_opNorm x

theorem reduced_scale (hp : q ≤ p) (hB : 1 ≤ (B:ℝ))
    (hg : (B:ℝ)^p * ‖g - (low Q Δ p).orthogonalProjectionOnto‖ ≤ 1) :
    (B:ℝ)^q * ‖reduced q g - (low Q Δ q).orthogonalProjectionOnto‖ ≤ 1 :=
  (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB hp) (reduced_norm hp)
    (norm_nonneg (reduced q g - (low Q Δ q).orthogonalProjectionOnto)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
