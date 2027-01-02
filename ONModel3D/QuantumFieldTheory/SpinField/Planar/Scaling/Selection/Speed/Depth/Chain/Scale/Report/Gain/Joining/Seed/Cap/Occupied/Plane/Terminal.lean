module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Factor
import Mathlib.Tactic.NormNum

/-! Choose a single terminal chart before any depth, support or inversion center is specified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Lookup.Symmetry.Interval.Leg (power_top)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {β : ℕ}
local notation "mesh₀" => Recovery.Letter.Bump.mesh

theorem periodic (M : Projection.Registration.Model F) (hβ : _root_.Odd β)
    (h₁ : 1 < β) (hp : F.period = β) :
    ∃ H : ℕ, (∃ p : ℤ, (mesh₀ H).val = F.period^p) ∧
      Projection.Registration.Patch.Mesh M 96 (resolution H) := by
  have hz : ∃ p : ℤ, (mesh₀ 0).val = F.period^p := by
    refine ⟨0,?_⟩
    change (width 0:ℝ)⁻¹ = _
    norm_num [width]
  have ht : Tendsto (refineAt 0 β) atTop atTop := by
    change Tendsto (fun k : ℕ => refineAt 0 β k) atTop atTop
    simpa [refineAt,width] using (power_top h₁)
  obtain ⟨k,hk⟩ := (ht.eventually (mesh_top M)).exists
  have he := refine_lattice (F := F) hβ (m := 1) (by rw [pow_one,hp]) hz k
  exact ⟨_,he,hk he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
