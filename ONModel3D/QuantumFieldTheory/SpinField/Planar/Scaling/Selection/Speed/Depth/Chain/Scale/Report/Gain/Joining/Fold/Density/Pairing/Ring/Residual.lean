module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Resolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The earlier report is enclosed by the inner edge of the later one. Use the same microscopic sensor to compare its real and absolute free prices. -/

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


open Recovery.Letter.Restart (Repeated)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Real (exp)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {M τ : ℝ} {n₀ : ℕ}

set_option maxHeartbeats 1200000 in
theorem residual (hq : Measured P ν Q) (hr : Repeated L P.read)
    (hp : Relay.Restore.Passive hc P j τ)
    (ht : Relay.Relative.Resolution ν j N n₀ τ)
    (hn : n₀ ≤ width L) (u : Placed m N j a p) (v : Placed m N j d p)
    (hd : 16*a ≤ d) :
    Residual Q (v.sample hc) (u.sample hc) P Z (width L*d) (exp (-((j:ℝ)^2))) := by
  have hw : n₀ ≤ width L*d :=
    hn.trans (Nat.le_mul_of_pos_right _ (by have := v.room.minimum; omega))
  exact ht hc P Q hr hq hp v (by omega) hw (u.previous v hc (by omega)).uses

set_option maxHeartbeats 1500000 in
theorem average (hq : Measured P ν Q) (hr : Repeated L P.read)
    (hp : Relay.Restore.Passive hc P j τ)
    (ht : Relay.Relative.Resolution ν j N n₀ τ) (hn : n₀ ≤ width L)
    (he : exp (-((j:ℝ)^2)) ≤ η) (hm : Forward ν M)
    (u : Placed m N j a p) (v : Placed m N j d p) (hd : 16*a ≤ d)
    (f : Entry.Output A (TreeJet.Layout.report m (j^N) a p) → Direction)
    (H : ℝ) (hH : 0 ≤ H) (hf : ∀ i, testNorm k r (f i) ≤ H) :
    ((v.sample hc).reference P Z (width L*d) (width L*d)).mean
      (Q.average (v.sample hc) (u.sample hc) (fun i => testNorm k r (f i))) ≤
        M*((u.sample hc).reference P Z (width L*a) (width L*a)).mass k r f + η*H := by
  have ha : 0 < width L*a := Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) (by have := u.room.minimum; omega)
  have hw : width L*a ≤ width L*d := Nat.mul_le_mul_left _ (by omega : a ≤ d)
  have hu : (u.sample hc).Housed P Z (width L*a) := u.housed hc P (by omega)
  exact ((residual hq hr hp ht hn u v hd).mass ha hw hm hu f hH hf (width L*d)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hH))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
