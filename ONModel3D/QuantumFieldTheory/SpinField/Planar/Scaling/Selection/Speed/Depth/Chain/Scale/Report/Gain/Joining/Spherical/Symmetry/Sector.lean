module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Reading

/-! Restrict the full magnetic band to invariant observations orthogonal to the vacuum, at every stationary law. -/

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

namespace Symmetry

open Filter
open Recovery.Letter.Restart.Symmetry (Signed Group3 spin_component)
open Letter.Packet.Field.Annulus.Symmetry (Internal factor)
open scoped Topology Classical
open Stress.Insertion.Radial (Band UnitRadius flow flow_symm band_invariant band_mono Eigen)
open Submodule (mem_orthogonal_singleton_iff_inner_left mem_orthogonal_singleton_iff_inner_right)
open Letter.Packet.Field.Annulus (Local)
open Meet.Restart.Tagged

variable (s : Data Q K Δ) (ho : Interaction.OrthogonalLaw Q)
    {p : ℝ}

abbrev sector (p : ℝ) : Submodule ℝ (Hall K Δ) :=
  (Band (magneticExtension K) Δ p ⊓ fixed s ho) ⊓ (ℝ ∙ vacuum K Δ)ᗮ

theorem sector_low (p : ℝ) : sector s ho p ≤ Band (magneticExtension K) Δ p :=
  le_trans inf_le_left inf_le_left

theorem sector_finite (p : ℝ) [FiniteDimensional ℝ (Band (magneticExtension K) Δ p)] :
    FiniteDimensional ℝ (sector s ho p) :=
  Submodule.finiteDimensional_of_le (sector_low s ho p)

include s in
theorem flow_vacuum {t : ℝ} (ht : UnitRadius t) :
    flow (magneticExtension K) Δ t (vacuum K Δ) = vacuum K Δ := by
  let r : Spacing := ⟨_,ht.1⟩
  let R : Spacing := ⟨1,one_pos⟩
  let P : Inner Q 0 r := ⟨_,Law.constant_mem Q 0 _⟩
  have h := nested s 0 (r := r) (R := R) (t := r) (one_mul _).symm ht.2 P
  dsimp only at h
  rw [constant_image s R _ rfl,constant_image s r P rfl] at h
  exact h.symm

include s in
theorem vacuum_low (hp : 0 ≤ p) : vacuum K Δ ∈ Band (magneticExtension K) Δ p := by
  have h : Eigen (magneticExtension K) Δ 0 (vacuum K Δ) := by
    intro t ht
    rw [Real.rpow_zero,one_smul,flow_vacuum s ht]
  exact band_mono hp h.band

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

end Symmetry

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
