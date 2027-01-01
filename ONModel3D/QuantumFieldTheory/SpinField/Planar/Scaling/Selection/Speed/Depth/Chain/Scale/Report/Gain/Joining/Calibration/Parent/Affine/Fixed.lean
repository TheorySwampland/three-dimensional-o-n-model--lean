module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Rule

/-! Every normalized singleton input agrees with one common value after recentering. -/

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

omit [Fintype A] in
theorem Uniform.inputs_eq (hd : Uniform β η d) (i j : Site) :
    inputs l h m d i = inputs l h m d j :=
  funext fun _ => funext fun a => hd.flat l h _ _ a

omit [Fintype A] in
theorem Uniform.invariant (hd : Uniform β η d) (i : Site) :
    Fixed β action (inputs l h m d i) := by
  intro g
  funext k a
  rw [Symmetry.move,letter_apply]
  unfold inputs
  exact (normalized l h g (hd.strong _ g a)).trans (hd.flat l h _ _ _)

theorem Uniform.centered (hd : Uniform β η d) (hp : ∀ g a, p.mass (β g a) = p.mass a)
    (i : Site) : Fixed β action (Symmetry.based p (inputs l h m d i)) := by
  intro g
  rw [move_based β action p _ hp,hd.invariant (h := h) l i g]

theorem Uniform.fixed (hd : Uniform β η d) (hp : ∀ g a, p.mass (β g a) = p.mass a)
    (hy : Selected β y) (i : Site) (g : Group3) (a : A) :
    Symmetry.Cube.push g (y.output (Symmetry.based p (inputs l h m d i)) a) =
      y.output (Symmetry.based p (inputs l h m d i)) (β g a) := by
  have hh := congrFun (hy.fixed _ (hd.centered (h := h) l hp i) g⁻¹) (β g a)
  rw [letter_apply,action,inv_inv,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
