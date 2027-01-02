module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pairing.Fare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Settle the two reports on a common ambient cylinder. The enlargement does not change the individual physical radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset WordJet TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Relay.Layout (Placed domain)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d t k L B : ℕ} {p q : Site}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Sensor A 0 L}
    {K : Channel (width m) A} {Q : Model (↥(domain m j) → A)}
    {C r δ η H e : ℝ}
local notation "R" => TreeJet.Layout.outer m (j^N)
local notation "O" => fun d p => TreeJet.Entry.Output A (TreeJet.Layout.report m (j^N) d p)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 1700000 in
theorem terminal (hc : Meet.Mixing.Interior K)
    (h : TwoBox ν C) (hv : Measured P ν Q)
    (hB : TreeJet.Layout.budget m N ≤ B) (hs : StableLaw K B j k r δ η Q) (hδ : 0 ≤ δ)
    (u : Placed m N j d p) (v : Placed m N j t q)
    (hsep : 4*((d:ℝ)+t) < ‖p-q‖)
    {f : (O) d p → Direction} {g : (O) t q → Direction}
    {X Y : (↥(domain m j) → A) → Direction}
    (hx : Prediction Q k r ↑((R) d p) (u.sample hc) X f H e)
    (hy : Prediction Q k r ↑((R) t q) (v.sample hc) Y g H e) :
    testNorm k r (Q.law (X * Y)) ≤
      (1+δ) * (C * (((u.sample hc).reference P (center 0 L p) (width L*d) (width L*d)).mass k r f *
        ((v.sample hc).reference P (center 0 L q) (width L*t) (width L*t)).mass k r g)) +
      (η*H^2 + 2*e*H) := by
  have hd := disjoint_outer u v hsep
  have hb : 1 ≤ B := by unfold TreeJet.Layout.budget at hB; omega
  have hh : Q.Faithful ((u.sample hc).join (v.sample hc)) k r δ η :=
    hs (Nat.le_mul_of_pos_left _ hb) (Entry.joined_sensed hB u.large
      ((u.sensor hc).bundle.mono (Set.Subset.refl _) (Nat.le_mul_of_pos_left _ u.positive))
      ((v.sensor hc).bundle.mono (Set.Subset.refl _) (Nat.le_mul_of_pos_left _ u.positive)) hd)
  have hm : 1 ≤ width L*d := Nat.mul_pos (Block.width_pos _) (by have := u.room.minimum; omega)
  have hn : 1 ≤ width L*t := Nat.mul_pos (Block.width_pos _) (by have := v.room.minimum; omega)
  exact joint hx hy hd hδ hh
    (fare h hv (u.sensor hc).uses (v.sensor hc).uses hd hm hn
      (u.housed hc P (by omega)) (v.housed hc P (by omega)) (disjoint_box L hsep) f g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
