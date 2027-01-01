module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Fixed

/-! Read the correction on a fixed input and Turn.Draw.carry the complete law. -/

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

open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Meet.Terminal (rule)
open Symmetry (Fixed move move_based letter_apply)
open Symmetry.Cube (action)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q : ℝ}
    {η : Wide} {m n : ℕ} {β : Group3 →* Equiv.Perm A}
    (l : Length F u r δ) {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} {y : Solution b h o U hc J C}
    {p : Law A} {d : Entries A F (r*(1/2+δ)) r}
    {P : Site → Word A m → Law A}

theorem corrected (hd : Uniform β η d) (hp : ∀ g a, p.mass (β g a) = p.mass a)
    (hy : Selected β y) (ht : 0 ≤ t) (hu : t < 1/2)
    (hk : Natural β t (fun _ => rule hc 0))
    (hv : ∀ i w a, (P i w).mass a =
      (rule hc 0 w).mass a + y.edit.change p (inputs l h m d i) w a) :
    Natural β t P := by
  intro g i j w v hw a
  rw [hv,hv,hd.inputs_eq (h := h) l i j]
  exact congrArg₂ (· + ·) (hk g i j w v hw a)
    (change_word (hy.correction p _ (hd.centered (h := h) l hp j))
      (y.edit.change_inner p _) ht hu g w v hw a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
