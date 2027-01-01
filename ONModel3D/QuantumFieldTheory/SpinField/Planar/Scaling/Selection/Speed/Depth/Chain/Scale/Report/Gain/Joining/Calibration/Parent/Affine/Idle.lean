module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Active

/-! The ordinary letters transform at the actual centers of the free children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Support (Space Fiber)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Cluster (Scheme)
open Precision.Raise (active idle)

variable {κ A : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
    (s : Scheme F u r H δ m n)
local notation "v" => r*(1/2+δ)
variable (p : Packet H D) (q : Packet H E)
    (hd : Disjoint (Register.support D) B) (he : Disjoint (Register.support E) B')
    (a : A) (hD : Turn.Draw.carry (travel g z) D = E) (hB : B.image (travel g z) = B')
    (x : Record A p B)
open Recovery.Letter.Restart.Symmetry (point_linear point_linear_apply embed_site)

theorem rotate_letter {U : A → Slot.Mass F u}
    (hu : Symmetry.Spatial.Strong β η U) (g : Group3) (a : A) :
    Turn.Same η (Symmetry.Cube.push g (U a)) (U (β g a)) := by
  have h := hu g⁻¹ (β g a)
  rw [Symmetry.Cube.action,inv_inv,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at h
  exact h

theorem ordinary (hr : r ≤ 1) (hp : ∃ k : ℤ, r = F.period^k)
    (U : A → Slot.Mass F u) (hu : Symmetry.Spatial.Strong β η U) :
    Twin η g (r • embed z) (idle s η hr hp U B x.2)
      (idle s η hr hp U B' (transfer p q hd he a (β g) hD hB x).2) := by
  have hf : Fits g 0 (r • embed z) (rank hB)
      (Precision.Raise.ordinary s hr hp B) (Precision.Raise.ordinary s hr hp B') := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change r • (0 : QFTInfra.Foundation.Point 2) + r • embed (B'.equivFin.symm (rank hB i)).val =
      point_linear g.1 (r • embed (B.equivFin.symm i).val) + _
    rw [smul_zero,zero_add,rank_eq hB,travel_apply,map_add,smul_add,
      map_smul,embed_site,point_linear_apply g.1,add_comm]
  unfold idle
  refine hf.product s.protect s.small _ _ (fun i => ?_)
  rw [at_idle]
  exact single (rotate_letter hu g _) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
