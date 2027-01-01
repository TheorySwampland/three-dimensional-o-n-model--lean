module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Duo

/-! The missing-site signs and both parent laws transform in the same order. -/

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
variable [Fintype A] (p : Packet H D) (q : Packet H E)
    (hY : Y.image (travel g z) = Y') (hD : Turn.Draw.carry (fine m g z) D = E)
    (a : A) {P L : Site → Word A m → Law A}
    (hp : Natural β t P) (hl : Natural β t L)
    {M : Finset ↥Y} {M' : Finset ↥Y'}
    (hm : ∀ i, i ∈ M ↔ along hY i ∈ M')
local notation "J" => zone m t

theorem transport_law (x : Record A p (Precision.Raise.children (zone m t) Y D))
    {c : ↥Y → A} {d : ↥Y' → A} (hcd : Compatible β g z c d) (i : ↥Y)
    (hp : Natural β t P) :
    (laws J a P Y p x i).mass (c i) =
      (laws J a P Y' q (transfer p q (child_free _ _ _) (child_free _ _ _) a
        (β g) hD (shifted_children (t := t) hY hD) x) (along hY i)).mass (d (along hY i)) := by
  rw [hcd i (along hY i) rfl]
  exact hp g i.val _ _ _ (read β a p q hY hD x i.property) _

include hp hl hm in
theorem transport_kernel (x : Record A p (Precision.Raise.children (zone m t) Y D))
    {c : ↥Y → A} {d : ↥Y' → A} (hcd : Compatible β g z c d) :
    kernel M (laws J a P Y p x) (laws J a L Y p x) c =
      let x' := transfer p q (child_free _ _ _) (child_free _ _ _) a
        (β g) hD (shifted_children (t := t) hY hD) x
      kernel M' (laws J a P Y' q x') (laws J a L Y' q x') d := by
  simp only [kernel]
  refine Fintype.prod_equiv (along hY) _ _ fun i => ?_
  by_cases hh : i ∈ M <;> simp only [← hm i,hh,ite_true,ite_false,transport_law p q hY hD a x hcd i hp,transport_law p q hY hD a x hcd i hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
