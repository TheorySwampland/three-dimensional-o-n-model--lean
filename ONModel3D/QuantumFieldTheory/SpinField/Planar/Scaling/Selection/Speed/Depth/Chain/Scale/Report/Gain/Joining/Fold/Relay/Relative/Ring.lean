module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Template.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Relate the same free references to the physical input and each term of the retained column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
open Real (exp)
open TreeJet (Kernel Model Measured Residual bias)
open Relay.Layout (Placed Plan wall)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m N j B n i L n₀ : ℕ} {p : Site}
    {R ρ τ b r : Spacing} {δ η : ℝ}
    {A I : Type} [Fintype A] [Fintype I] {K : Channel (width m) A}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}

attribute [local instance] Panel.finite

variable (h : Plan m N j B n p R ρ τ b r) (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L)
local notation "Y" => h.panel hc P
local notation "M" => wall L B R r i
local notation "α" => center 0 L p

theorem uses (hi : i ≤ n) : ((Y i).kernel).Uses (Y i).region := by
  cases i with
  | zero => exact Layout.read_uses A _
  | succ i =>
    rw [h.panel_next hc P (Nat.le_of_succ_le hi)]
    exact ((h.zone i (Nat.le_of_succ_le hi)).placed.sensor hc).uses

theorem after (hi : i ≤ n) :
    (Y (i+1)).charge = (Y (i+1)).kernel.reference P α M (B*M) := by
  rw [h.panel_next hc P hi]
  rfl

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (hd : Resolution ν j N n₀ δ) (hr : Repeated L P.read)
    (hm : Measured P ν Q) (hs : Restore.Passive hc P j δ) (he : exp (-((j:ℝ)^2)) ≤ η)

include hd hr hm hs he in
theorem residual (hi : i ≤ n) (hn : n₀ ≤ M)
    {V : Kernel (↥(Layout.domain m j) → A) I}
    (hv : V.Uses ↑(TreeJet.Layout.inner m (j^N) (Layout.height R (Layout.level b r i)) p)) :
    Residual Q (Y (i+1)).kernel V P α M η := by
  rw [h.panel_next hc P hi]
  exact TreeJet.Physical.Residual.enlarge
    (hd hc P Q hr hm hs (h.zone i hi).placed (h.fit L i) hn hv) he

include hd hr hm hs he in
theorem ring (hi : i ≤ n) (hn : n₀ ≤ M) :
    Residual Q (Y (i+1)).kernel (Y i).kernel P α M η :=
  residual h hc P hd hr hm hs he hi hn ((uses h hc P hi).mono (h.before hc P hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
