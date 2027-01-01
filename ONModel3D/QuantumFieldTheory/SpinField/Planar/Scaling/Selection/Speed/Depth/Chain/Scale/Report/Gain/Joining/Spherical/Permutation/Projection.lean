module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Sector

/-! Identify the centered projection on a moving law with the original sector at the orthogonal base point. -/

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

namespace Permutation

open Symmetry (vacuum_low)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm band_invariant band_mono Eigen)
open Submodule (mem_orthogonal_singleton_iff_inner_left mem_orthogonal_singleton_iff_inner_right)
open Letter.Packet.Field.Annulus (Local)
open Meet.Restart.Tagged
open Equator.Rigid (normalizedKernel normalizedLaw)

variable (s : Data Q K Δ) (ho : SignedLaw Q)
    {p : ℝ}

variable [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)]
    [FiniteDimensional ℝ (sector s ho p)]

theorem projection (hp : 0 ≤ p) (x : Hall K Δ) :
    (sector s ho p).starProjection x =
      (Band (magneticExtension K) Δ p).starProjection (average s ho x) -
        ⟪x,vacuum K Δ⟫ • vacuum K Δ := by
  let V := Band (magneticExtension K) Δ p
  let y := V.starProjection (average s ho x)
  have h₁ := vacuum_low s hp
  have h₂ := vacuum_fixed s ho
  have h₃ := average_mem s ho x
  have hy : y ∈ fixed s ho := by
    intro g
    unfold y V
    rw [action_starProjection,h₃ g]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨⟨V.sub_mem (V.starProjection_apply_mem _) (V.smul_mem _ h₁),
      (fixed s ho).sub_mem hy ((fixed s ho).smul_mem _ h₂)⟩,?_⟩ ?_
  · apply mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,vacuum_unit s,one_pow,mul_one,
      V.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr h₁,
      inner_average s ho _ h₂,sub_self]
  intro w hw
  rw [inner_sub_left,inner_sub_left,real_inner_smul_left,
    mem_orthogonal_singleton_iff_inner_right.mp hw.2,mul_zero,sub_zero,
    V.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hw.1.1,
    inner_average s ho _ hw.1.2,sub_self]

theorem base_fixed (v : Letter.Packet.Field.Radial.System Q Δ)
    (s₀ : Data (normalizedLaw Q) (normalizedKernel Q) Δ)
    (h : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    fixed s₀ (SignedLaw.of_orthogonal h) = Letter.Packet.Field.Annulus.Symmetry.fixed v h := by
  ext x
  rfl

theorem base_sector (v : Letter.Packet.Field.Radial.System Q Δ)
    (s₀ : Data (normalizedLaw Q) (normalizedKernel Q) Δ)
    (h : Interaction.OrthogonalLaw (normalizedLaw Q))
    (he : Network.Eliminate.low Q Δ p = Network.Eliminate.low Q Δ 3) :
    sector s₀ (SignedLaw.of_orthogonal h) p = Letter.Packet.Field.Annulus.Symmetry.sector v h 3 ⊓
      (ℝ ∙ vacuum (normalizedKernel Q) Δ)ᗮ := by
  change (Network.Eliminate.low Q Δ p ⊓ fixed s₀ (SignedLaw.of_orthogonal h)) ⊓ _ = _
  rw [he,base_fixed v]

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
