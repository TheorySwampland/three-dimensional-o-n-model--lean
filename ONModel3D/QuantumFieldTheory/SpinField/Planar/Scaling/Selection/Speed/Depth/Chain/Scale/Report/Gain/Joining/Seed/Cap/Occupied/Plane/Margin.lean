module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Unit

/-! Choose the removed lattice width before the experiment. The lower bound holds at every retained resolution and center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic.Placement (Layout stack place inside_place)
open Mixed (Graph)
open Projection.Registration (Model)
open Lens (View Away)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {u b B d : ℝ} {c : Point 2}
    {w z : Network.Flow.Family} {M : Projection.Registration.Model F}
    {r U : ℝ} {v : View F c r}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district)
open Kelvin (anchor)
variable {K m R N : ℕ} {i : Site}

theorem outer (hk : 2*(Lens.depth F U+1) ≤ K)
    (x : Point 2) (hx : x ∈ district m R i N K) :
    margin F U (Kelvin.size m R N).val ≤ ‖x-anchor i N‖ := by
  let s := Square.size (m+R+1)
  have hn : 0 < (width N:ℝ) := Nat.cast_pos.mpr (width_pos N)
  have h₀ : Inversion.ratio m s ≤ width s := mul_le_of_le_one_left (Nat.cast_nonneg _)
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (width_pos _)))
  have ht := mul_le_mul hk h₀
    (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos _))) (Nat.cast_pos.mpr (width_pos _))).le
    (Nat.cast_nonneg K)
  change (K:ℝ) * width s ≤ ‖(width N:ℝ) • x - embed i‖ at hx
  have he : (width N:ℝ) • (x - anchor i N) = (width N:ℝ) • x - embed i := by
    rw [anchor,smul_sub,smul_inv_smul₀ hn.ne']
  rw [← he,norm_smul_of_nonneg hn.le] at hx
  change 2*(Lens.depth F U+1) * ((width N:ℝ)⁻¹ * Inversion.ratio m s) ≤ _
  rw [mul_left_comm,inv_mul_le_iff₀ hn]
  exact ht.trans hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
