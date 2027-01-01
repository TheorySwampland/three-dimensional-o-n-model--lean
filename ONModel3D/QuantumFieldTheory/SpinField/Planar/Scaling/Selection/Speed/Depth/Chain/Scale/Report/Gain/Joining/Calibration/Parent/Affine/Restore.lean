module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Duo

/-! Restore the missing unmarked mass using the same product probability on both supports. -/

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
open Stress.Fixed.Construction.Mesh.Root (embed)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Precision (Activity)
open Precision.Raise (marked kernel laws applyRows child_free child_cover Covered)
open Precision.Lift (restoreSum)

variable {κ A : Type} {F : Frame κ} {u r H δ t : ℝ} {m n : ℕ}
    {X Y X' Y' B B' : Finset Site} {D E : Finset (Finset Site)}
    {η : Wide} {g : Group3} {z : Site} {β : Group3 →* Equiv.Perm A}
variable [Fintype A] {p : Law A}

def array (p : Law A) (X : Finset Site) := Law.array (fun _ : ↥X => p)

theorem probability (hp : ∀ g a, p.mass (β g a) = p.mass a)
    (e : X.image (travel g z) = Y) {c : ↥X → A} {d : ↥Y → A}
    (h : Compatible β g z c d) : (array p X).mass c = (array p Y).mass d := by
  change ∏ i, p.mass (c i) = ∏ j, p.mass (d j)
  refine Fintype.prod_equiv (along e) _ _ fun i => ?_
  rw [h i (along e i) rfl,hp]

theorem Duo.restore (hp : ∀ g a, p.mass (β g a) = p.mass a) (e : X.image (travel g z) = Y)
    {x : Activity A (Space F u r X) X} {y : Activity A (Space F u r Y) Y}
    {x₀ : Space F u r X} {y₀ : Space F u r Y} (h : Duo η β g z x y)
    (hh : Twin η g (r • embed z) x₀ y₀) :
    Duo η β g z (restoreSum (array p X) x x₀) (restoreSum (array p Y) y y₀) := by
  intro c d hcd
  rw [restoreSum,restoreSum,Activity.residue,Activity.residue,probability hp e hcd]
  exact ((h c d hcd).sub ((h.mass e).smul _)).add (hh.smul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
