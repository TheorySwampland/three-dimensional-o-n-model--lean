module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Trial

/-! The average of the finite adjustments solves the same problem
with the same two bounds. Its channel change is equivariant on each
fixed centered variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry

open Network Network.Flow Gap Gap.Ready
open Slot (Mass Room)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {m : ℕ} {u t γ C J : ℝ} {η : Wide}
    (β : Group3 →* Equiv.Perm A) (R : Group3 → Mass F u →L[ℝ] Mass F u)
    {b : Physical.Block F m u t} {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}

set_option maxRecDepth 2048 in
set_option maxHeartbeats 600000 in
theorem plan (hR : ∀ g, ‖R g‖ ≤ 1)
    (hk : Equivariant β (fun w a => (Meet.Terminal.rule hc 0 w).mass a))
    (ht : Closed β R (Ready.table b h o U))
    (y : Solution b h o U hc J C) :
    ∃ z : Solution b h o U hc J C, z.output = output β R y.output ∧ ∀ p V, Fixed β R (based p V) →
      Equivariant β (z.edit.change p V) := by
  refine ⟨⟨average β R y.edit,(average_fee β R y.edit hR).trans y.fee,
    output β R y.output,fun V => output_zero β R y.output V y.zero,?_,?_⟩,
    rfl,fun p V => equivariant β R y.edit p V⟩
  · intro p V a ha hv
    exact output_bound β R y.output V hR (fun p V => y.bound p V a ha) hv p
  intro T a
  have he := transport β R y.edit y.output (fun w a => (Meet.Terminal.rule hc 0 w).mass a)
    (Ready.table b h o U) hk ht
  have hi (t : Trial F u A m) : Equation y.edit y.output
      (fun w a => (Meet.Terminal.rule hc 0 w).mass a) (Ready.table b h o U |>.source t)
      (Ready.table b h o U |>.base t) (Ready.table b h o U |>.variation t)
      (Ready.table b h o U |>.test t) := by
    intro a
    have ha := y.exact t a
    rw [change_eq] at ha
    exact ha
  rw [change_eq]
  have eq := he hi T a
  rw [show (Ready.table b h o U).source T = T.source from rfl] at eq
  rw [show based T.probability T.children = T.source from rfl]
  exact eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
end
