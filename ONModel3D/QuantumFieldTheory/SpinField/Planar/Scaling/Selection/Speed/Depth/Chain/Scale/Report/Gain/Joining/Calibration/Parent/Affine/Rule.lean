module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Step

/-! The old rule is unchanged by modifying any letters outside its active zone. -/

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
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

def Natural (β : Group3 →* Equiv.Perm A) (t : ℝ) (P : Site → Word A m → Law A) :=
  ∀ (g : Group3) (i j : Site) (w v : Word A m),
    (∀ k ∈ zone m t, v (Recovery.Letter.Restart.Symmetry.digit g.1 m k) = β g (w k)) →
      ∀ a, (P i w).mass a = (P j v).mass (β g a)

omit [Fintype A] in
theorem change_word {f : Word A m → A → ℝ} (hf : Equivariant β f)
    (hi : Inner (Gap.Local.border m t) f) (ht : 0 ≤ t) (hu : t < 1/2)
    (g : Group3) (w v : Word A m) (hw : ∀ k ∈ zone m t, v (Recovery.Letter.Restart.Symmetry.digit g.1 m k) = β g (w k))
    (a : A) : f w a = f v (β g a) := by
  refine (hi w ((β g).symm ∘ v ∘ Recovery.Letter.Restart.Symmetry.digit g.1 m) ?_ a).trans ?_
  · intro k hk
    rw [Gap.Local.exact_radius m ht hu] at hk
    have hh : k ∈ zone m t := by
      refine (Letter.Period.Magnetic.Report.zone_iff ht _).mpr fun i => ?_
      refine le_trans ?_ (Nat.floor_le (show 0 ≤ t * width m by positivity))
      exact_mod_cast (abs_le.mpr ((box_mem_iff _ _).mp hk i))
    rw [Function.comp_apply,Function.comp_apply,hw k hh,Equiv.symm_apply_apply]
  simpa only [Equiv.symm_apply_apply] using hf g v (β g a)

theorem old_rule (hr : Carrier.Spin.Central m (Gap.Local.border m t) (rule hc))
    (hk : Carrier.Tier.Respects β K) (ht : 0 ≤ t) (hu : t < 1/2) :
    Natural β t (fun _ => rule hc 0) := by
  intro g i j w v hw a
  refine change_word (equivariant_rule hc hk) ?_ ht hu g w v hw a
  exact fun w v hv a => congrArg (fun x => (x : Law A).mass a) (hr 0 w v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
