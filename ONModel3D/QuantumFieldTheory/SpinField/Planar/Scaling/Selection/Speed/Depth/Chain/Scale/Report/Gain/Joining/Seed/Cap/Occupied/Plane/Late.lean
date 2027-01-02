module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Margin

/-! Choose one deletion width before every observation direction, and take both the registration and the movable pole on that mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center center_gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Match
open Recovery.Letter.Bump (mesh)
open Projection.Registration
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {b : ℝ} {M : Projection.Registration.Model F}
    {V : Finset Site} {N n : ℕ}

open Filter
open Precision.Visit (fine_mesh)
open scoped Topology

open Stress.Fixed.Construction.Mesh.Root (embed)
open Kelvin (size anchor)

theorem late (F : Frame κ) (m R : ℕ) (v : Site) :
    ∀ᶠ N in atTop, Nonempty (Lens.View F (anchor v N) (Kelvin.size m R N).val) := by
  have ha : Tendsto (fun N => QFTInfra.Foundation.radius (anchor v N)) atTop (𝓝 0) := by
    have ht := fine_mesh.mul_const (QFTInfra.Foundation.radius (embed v))
    rw [zero_mul] at ht
    exact ht.congr' (.of_forall fun N => (Stress.Geometry.radius_smul (Recovery.Letter.Bump.mesh N).property.le
      (embed v)).symm)
  have hs : Tendsto (fun N => (Kelvin.size m R N).val) atTop (𝓝 0) := by
    have ht := fine_mesh.mul_const (Inversion.ratio m (Square.size (m+R+1)))
    rw [zero_mul] at ht
    exact ht
  filter_upwards [ha.eventually (ge_mem_nhds zero_lt_one),
    hs.eventually (ge_mem_nhds (Lens.margin_pos F))] with N h₁ h₂
  exact ⟨Lens.choose F h₁ (Kelvin.size m R N).property h₂⟩

theorem common (F : Frame κ) (M : Projection.Registration.Model F)
    (U : ℝ) :
    ∃ K : ℕ, 2 ≤ K ∧ 2*(Lens.depth F U + 1) ≤ K ∧ ∀ v : Site, ∀ m R : ℕ,
      ∀ᶠ N in atTop, (∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p) →
        Patch.Mesh M 96 (resolution N) ∧
        Nonempty (Lens.View F (anchor v N) (Kelvin.size m R N).val) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(Lens.depth F U + 1))
  refine ⟨max 2 k,le_max_left ..,hk.le.trans (Nat.cast_le.mpr (le_max_right ..)),?_⟩
  intro v m R
  filter_upwards [mesh_top M,late F m R v] with N hm hv he
  exact ⟨hm he,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
