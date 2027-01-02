module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reveal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Program.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the physical sensor on the shared domain of the insertion and the magnetic leg. The logarithmic duration is j even when the thickness parameter is j to the power N. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical hiding halfTurn
open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Layout (Placed domain)
open Expense (Price Colored Commutes action)
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m L N j d a k B : ℕ} {K : Channel (width m) A}
    {p : Site} {ε γ η M Z : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {w : Price ν m ε} {hc : Meet.Mixing.Interior K}

structure Stage (w : Price ν m ε) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (N j k L B : ℕ) (γ η : ℝ)
    (Q : Model (↥(domain m j) → A)) : Prop where
  exponent : 2 ≤ N
  level : 1 ≤ L
  tolerance : 0 ≤ η
  budget : TreeJet.Layout.budget m N ≤ B
  sensor : ∃ P : Sensor A 0 L, Carrier.Spin.Covariant β (Carrier.reader P) ∧ Measured P ν Q
  respects : Respects β K
  symmetric : ∀ g : Group3, g.1 = 1 → Expense.Invariant Q k (action β (domain m j) g)
  transfer : Transferable K B j k γ w.δ η Q

variable (s : Stage w hc β N j k L B γ η Q)
include s

set_option maxHeartbeats 1200000 in
theorem Stage.contracts (h : Placed m N j d p) (v : Placed m N j a p) (hs : 16*a ≤ d) :
    Expense.Contracts Q (h.sample hc) (v.sample hc)
      (action β (TreeJet.Layout.report m (j^N) a p).2 halfTurn)
      (2 * (w.W * leg ν (height L d) / leg ν (a*width L))) := by
  obtain ⟨P,hp,hq⟩ := s.sensor
  have h₁ : 1 ≤ a*width L := Nat.mul_pos (by have := v.room.minimum; omega) (Block.width_pos _)
  have h₂ : a*width L ≤ height L d := Nat.mul_le_mul_right _ (by omega : a ≤ d/16)
  have h₃ : (h.sample hc).Uses (TreeJet.Layout.inner m (j^N) d p : Set Site)ᶜ :=
    (h.annular hc).uses.mono fun _ hx => hx.2
  have h₄ : Disjoint (TreeJet.Layout.outer m (j^N) a p : Set Site)
      (TreeJet.Layout.inner m (j^N) d p : Set Site)ᶜ :=
    disjoint_compl_right.mono_left (Finset.coe_subset.mpr (v.hidden h (by omega)))
  exact Expense.physical w.growth.free (Chain.Scale.Report.Gain.Trace.flips_covariant hp) hq h₂
    (w.wired (center 0 L p) _ _ h₁ h₂) (zero_le_one.trans w.bound)
    (v.sensor hc).uses h₃ h₄ ((position s.exponent v).tile L)
    ((position s.exponent h).hidden L) (Expense.sample_action s.respects (g := halfTurn) rfl _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
