module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Successor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The observation, free reference and color action on each ring all use the original placed sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring

open Critical hiding halfTurn
open NonGaussian Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Relay.Layout (Placed domain)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d a k L B : ℕ} {p : Site}
    {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {Q : Model (↥(domain m j) → A)} {r δ η : ℝ}
    {u : Placed m N j a p} {v : Placed m N j d p} {hc : Meet.Mixing.Interior K}
    {P : Sensor A 0 L}
local notation "Y" => u.sample hc
local notation "T" => v.sample hc
local notation "X" => TreeJet.Layout.outer m (j^N)
local notation "Z" => center 0 L p

open Chain.Scale.Report.Gain.Carrier.Tier (Respects)

def actual (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm A)
    (P : Sensor A 0 L) (v : Placed m N j d p) :
    Lag.Puncture.Trace.Ring A (domain m j) where
  Out := Entry.Output A (TreeJet.Layout.report m (j^N) d p)
  finite := inferInstance
  kernel := v.sample hc
  charge := (v.sample hc).reference P (center 0 L p) (width L*d) (width L*d)
  action := Expense.action β (TreeJet.Layout.report m (j^N) d p).2
  region := ↑(TreeJet.Layout.outer m (j^N) d p)

theorem colored (hk : Respects β K)
    (hi : ∀ g : Group3, g.1 = 1 → Expense.Invariant Q k (Expense.action β (domain m j) g))
    (f : Fin 2 → Entry.Output A (TreeJet.Layout.report m (j^N) a p) → Direction)
    (hf : Expense.Colored (Expense.action β (TreeJet.Layout.report m (j^N) a p).2) k f)
    (u : Placed m N j a p) (v : Placed m N j d p)
    (hc : Meet.Mixing.Interior K) (r δ : ℝ) :
    Expense.Colored (Expense.action β (TreeJet.Layout.report m (j^N) d p).2) k
      (fun i => Q.predict (v.sample hc) (u.sample hc) k r δ (f i)) :=
  hf.step hi (fun _ hg => Expense.sample_action hk hg _)
    (fun _ hg => Expense.sample_action hk hg _) r δ

theorem positive [Nonempty A] (v : Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (Q : Model (↥(domain m j) → A))
    (o : Entry.Output A (TreeJet.Layout.report m (j^N) d p)) : 0 < Q.charge (v.sample hc) o :=
  sum_pos (fun x _ => mul_pos (Q.positive x) (UniqueCFT.Report.Law.positive _ o)) univ_nonempty

theorem faithful [Nonempty A] (v : Placed m N j d p) (hc : Meet.Mixing.Interior K)
    (hB : TreeJet.Layout.budget m N ≤ B)
    (h : StableLaw K B j k r (Wedge.tolerance k) η Q) :
    Q.Faithful (v.sample hc) k r (Wedge.tolerance k) η := by
  have hw := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hb : 1 ≤ B := by unfold TreeJet.Layout.budget at hB; omega
  exact h (Nat.le_mul_of_pos_left j hb)
    ((v.sensor hc).bundle.sensed.widen (Entry.cost_le hB v.large))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
