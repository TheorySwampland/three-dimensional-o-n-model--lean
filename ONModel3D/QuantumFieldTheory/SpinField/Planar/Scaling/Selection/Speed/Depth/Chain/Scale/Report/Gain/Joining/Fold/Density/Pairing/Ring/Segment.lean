module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Leading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Ring.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All fields of the segment refer to the same ambient table and the same pair of concentric measurements. No prediction of the second color is chosen separately. -/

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
open Equator.Window.Ramp.Budget.Plan.Scale (State leg)
open Recovery.Letter.Restart (Repeated)
open Selection.Observation.Estimate
open Real (exp)
open Lag.Puncture
open TreeJet.Elevation (height)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : State} {M N₁ ε τ : ℝ} {n₀ : ℕ} {w : Expense.Price ν m ε}

set_option maxHeartbeats 2400000 in
theorem segment (s : Initial.Stage w hc β N j k L B r η Q)
    (hs : StableLaw K B j k r (Wedge.tolerance k) η Q)
    (hP : Carrier.Spin.Covariant β (Carrier.reader P)) (hq : Measured P ν Q)
    (hr : Repeated L P.read) (hp : Relay.Restore.Passive hc P j τ)
    (ht : Relay.Relative.Resolution ν j N n₀ τ) (hn : n₀ ≤ width L)
    (he : exp (-((j:ℝ)^2)) ≤ η)
    (hU : Single.Uniform ν w.exponent N₁) (hm : Forward ν M)
    (u : Placed m N j a p) (v : Placed m N j d p) (hd : 16*a ≤ d) :
    Lag.Puncture.Trace.Segment Q k r w.δ η (actual hc β P u) (actual hc β P v)
      (2*(w.W*leg ν (height L d)/leg ν (width L*a)))
      (M*N₁*Single.price ν w.exponent (width L*a) (height L d)) M := by
  have h₄ : 4*a ≤ d := by omega
  have ha : 1 ≤ width L*a := Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) (by have := u.room.minimum; omega)
  have hu : (u.sample hc).Housed P Z (width L*a) := u.housed hc P (by omega)
  have ho : (v.sample hc).Uses (TreeJet.Layout.outer m (j^N) a p : Set Site)ᶜ :=
    (v.annular hc).uses.mono fun _ hx h => hx.2 (u.hidden v h₄ h)
  have hodd := s.contracts v u hd
  rw [Nat.mul_comm a] at hodd
  refine ⟨Finset.coe_subset.mpr ((u.hidden v h₄).trans Relay.Layout.nested),ho,
    u.transition v hc h₄ s.budget s.transfer,
    v.accurate hc s.budget (u.previous v hc h₄) (fun _ _ _ => rfl) s.transfer,
    faithful v hc s.budget hs,
    fun f hf => colored s.respects s.symmetric f hf u v hc r w.δ, hodd,
    leading s.exponent w.growth.free hc s.respects hP hq hU hm u v hd,?_,?_⟩
  · exact fun f n => fare_reference (u.sample hc) P w.growth.free hq Z ha hm hu (width L*a) f
  exact average hq hr hp ht hn he hm u v hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing.Ring
end
