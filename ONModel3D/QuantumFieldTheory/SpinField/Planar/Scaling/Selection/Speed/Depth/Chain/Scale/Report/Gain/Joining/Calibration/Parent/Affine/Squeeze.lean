module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Raw

/-! The packet rescaling cancels one factor of the grid width in its shift. -/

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
open Precision.Raise (Covered)

theorem scaled (m : ℕ) (r : ℝ) (z : Site) :
    (width m:ℝ)⁻¹ • (r • embed (width m • z)) = r • embed z := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_comm (width m:ℝ)⁻¹ r,
    inv_smul_smul₀ (Register.width_real m).ne']

theorem squeeze (hy : Precision.Circuit.Fits m u r δ Y D) (hy' : Precision.Circuit.Fits m u r δ Y' E)
    (hb : Covered m Y B) (hb' : Covered m Y' B')
    {x : Space F (v) r (Register.support D ∪ B)} {y : Space F (v) r (Register.support E ∪ B')}
    (h : Twin η g (r • embed (width m • z)) x y) :
    Twin η g (r • embed z) (Precision.Circuit.squeeze s η hy hb x) (Precision.Circuit.squeeze s η hy' hb' y) := by
  have hf : Fits g (r • embed (width m • z)) (r • embed z) (Equiv.refl (Fin 1))
      (Precision.Circuit.place s hy hb) (Precision.Circuit.place s hy' hb') := by
    refine ⟨fun _ => rfl,fun i => ?_⟩
    change (width m:ℝ)⁻¹ • (r • embed (width m • z)) + 0 =
      Recovery.Letter.Restart.Symmetry.point_linear g.1 0 + r • embed z
    rw [scaled,add_zero,map_zero,zero_add]
  rw [Precision.Circuit.squeeze_apply,Precision.Circuit.squeeze_apply]
  exact hf.product s.protect (s.room.trans_lt s.small) _ _ (fun _ => h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
