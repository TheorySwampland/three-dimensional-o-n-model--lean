module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Stage
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a single physical spin column for the two colored observations. The first-mode error is charged in the starting free box. -/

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


open Chain.Scale.Report.Gain
open Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open Lag.Puncture

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : State} {M N₁ α : ℝ}

set_option maxHeartbeats 1800000 in
theorem leading (hN : 2 ≤ N)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hk : Respects β K)
    (hP : Carrier.Spin.Covariant β (Carrier.reader P)) (hq : Measured P ν Q)
    (hU : Single.Uniform ν α N₁) (hm : Forward ν M)
    (u : Placed m N j a p) (v : Placed m N j d p) (hd : 16*a ≤ d) :
    ∃ H, Lag.Puncture.Trace.Mode Q (v.sample hc) (u.sample hc)
      ((u.sample hc).reference P Z (width L*a) (width L*a))
      (Expense.action β (TreeJet.Layout.report m (j^N) a p).2) H
      (M*N₁*Single.price ν α (width L*a) (height L d)) := by
  have ha : 1 ≤ width L*a := Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) (by have := u.room.minimum; omega)
  have hw : width L*a ≤ height L d := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega : a ≤ d/16)
  have ho : (v.sample hc).Uses (TreeJet.Layout.inner m (j^N) d p : Set Site)ᶜ :=
    (v.annular hc).uses.mono fun _ hx => hx.2
  have hs : Disjoint (TreeJet.Layout.outer m (j^N) a p : Set Site)
      (TreeJet.Layout.inner m (j^N) d p : Set Site)ᶜ :=
    disjoint_compl_right.mono_left (Finset.coe_subset.mpr (u.hidden v (by omega)))
  have hu : (u.sample hc).Housed P Z (width L*a) := u.housed hc P (by omega)
  exact ⟨Wedge.projection ν Q P (v.sample hc) Z,
    Lag.Puncture.Trace.physical hν hU hm hq ha hw (u.sensor hc).uses ho hs hu
      (ho.obs P ((Initial.position hN v).hidden L)) (positive v hc Q) hP
      (fun _ hg => Expense.sample_action hk hg _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
