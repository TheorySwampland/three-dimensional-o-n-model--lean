module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Reading

/-! The centered sector of the moving law and its projected local readings are stable. -/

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

open Symmetry (vacuum_low flow_vacuum local_mean)

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm band_invariant band_mono Eigen)
open Submodule (mem_orthogonal_singleton_iff_inner_left mem_orthogonal_singleton_iff_inner_right)
open Letter.Packet.Field.Annulus (Local)
open Meet.Restart.Tagged

variable (s : Data Q K Δ) (ho : SignedLaw Q)
    {p : ℝ}

abbrev sector (p : ℝ) : Submodule ℝ (Hall K Δ) :=
  (Band (magneticExtension K) Δ p ⊓ fixed s ho) ⊓ (ℝ ∙ vacuum K Δ)ᗮ

theorem sector_low (p : ℝ) : sector s ho p ≤ Band (magneticExtension K) Δ p :=
  le_trans inf_le_left inf_le_left

theorem sector_finite (p : ℝ) [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)] :
    FiniteDimensional ℝ (sector s ho p) :=
  Submodule.finiteDimensional_of_le (sector_low s ho p)

theorem stable (p : ℝ) {t : ℝ} (ht : UnitRadius t) :
    ∀ v ∈ sector s ho p, flow (magneticExtension K) Δ t v ∈ sector s ho p := by
  intro v hv
  refine ⟨⟨band_invariant s.conformal s.bounded ht p _ hv.1.1,flow_fixed s ho ht hv.1.2⟩,?_⟩
  apply mem_orthogonal_singleton_iff_inner_right.mpr
  rw [← flow_symm s.conformal s.bounded ht,
    flow_vacuum s ht]
  exact mem_orthogonal_singleton_iff_inner_right.mp hv.2

variable [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)]

theorem preserve (hp : 0 ≤ p) {v : Hall K Δ}
    (hv : v ∈ fixed s ho) (hz : ⟪v,vacuum K Δ⟫ = 0) :
    (Band (magneticExtension K) Δ p).starProjection v ∈ sector s ho p := by
  let V := Band (magneticExtension K) Δ p
  refine ⟨⟨V.starProjection_apply_mem v,fun g => ?_⟩,?_⟩
  · rw [action_starProjection, hv g]
  apply mem_orthogonal_singleton_iff_inner_left.mpr
  rw [V.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (vacuum_low s hp)]
  exact hz

theorem project_local {G : Reference.Source} (hg : Reference.Generates G Q)
    {r : Spacing} {H : Field 2 → ℝ} (h : Local r H) (hp : 0 ≤ p)
    (hi : ∀ g, H ∘ Omit.transform g =ᵐ[Q.toMeasure] H) (hz : (∫ ω, H ω ∂Q.toMeasure) = 0) :
    (Band (magneticExtension K) Δ p).starProjection (Heat.read s hg h) ∈ sector s ho p :=
  preserve s ho hp (local_fixed s ho hg h hi) ((local_mean s hg h).trans hz)

end Permutation

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
