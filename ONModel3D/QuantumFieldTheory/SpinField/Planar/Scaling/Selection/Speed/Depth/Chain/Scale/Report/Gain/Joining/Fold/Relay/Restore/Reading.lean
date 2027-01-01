module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.One
import Mathlib.Tactic.Positivity

/-! Forecast the bounded local spin directly on its thick sensor. Both wall readings are computed on their own reference laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1500000

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Reference Recovery.Letter
open Recovery.Letter.Restart (Repeated)
open Block (width width_pos center region)
open TreeJet (Kernel)
open TreeJet.Layout (Room diameter bias)
open TreeJet.Elevation (height)
open Recovery.Layer.Band.Tree (combine iterate)
open Real Finset Filter
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n₀ L r : ℕ} {p x y : Site} {a : Signal.Mark} {ρ q : Spacing}
    {C D δ η : ℝ}
local notation "z" => center 0 L (Prod.fst a)
local notation "t" => diameter ρ a
local notation "wall" => (diameter ρ a * width L)
local notation "W₀" => TreeJet.Layout.sensor m N ρ j a

open Meet.Terminal (rule)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {S : Finset Site} {P : Sensor A 0 L}
local notation "scale" => TreeJet.Layout.depth m (j^N) t
local notation "H" => TreeJet.Layout.reach m (j^N) t
local notation "X₀" => TreeJet.Thick.origin hν q (Prod.snd (Prod.snd a))

def Passive (hc : Meet.Mixing.Interior K) (P : Sensor A 0 L) (j : ℕ) (δ : ℝ) :=
  ∀ l, l+1 ≤ j → ∀ b ≥ 4, (iterate (rule hc) P l).output.Small b (Recovery.Layer.Band.domain b) δ

def reading (hν : IsFreeBoundaryState betaChi ν) (P : Sensor A 0 L)
    (e : TreeJet.Entry.support K (TreeJet.Layout.sensor m N ρ j a) ⊆ S)
    (q : Spacing) (y : Site) :=
  TreeJet.Thick.forecast ν (fun i => (TreeJet.Entry.sample K _ e).obs P i ∘ StatisticalMechanics.shift (-y))
    (predict (height L (diameter ρ a)) (TreeJet.Thick.origin hν q a.2.2))

theorem recover (h : Layout.Placed m N j t a.1) (hc : Meet.Mixing.Interior K)
    (hr : Repeated L P.read) (hw : Passive hc P j δ)
    (hv : TreeJet.Thick.Twin ν δ k n₀ j) (hk : k ≤ N) (hn : n₀ ≤ wall)
    (hy : dist z y ≤ 10*(width L:ℝ)) (hD : 0 < D)
    (ht : Test (predict (height L t) X₀) D)
    (e : TreeJet.Entry.support K W₀ ⊆ S) :
    let f := reading hν P e q y
    let Y := (TreeJet.Entry.sample K _ e).shifted P y f
    (∀ i, |f i| ≤ D) ∧ wallReading ν (Y - predict (height L t) X₀) wall ≤ D * exp (-((j:ℝ)^2)) ∧
      wallReading (freeCube wall) (Y - predict (height L t) X₀) wall ≤ D * exp (-((j:ℝ)^2)) := by
  let u := TreeJet.Layout.origin m (j^N) t a.1
  let o := bias m (j^N) t L a.1 y
  let W := TreeJet.Entry.sample K _ e
  let U := (iterate (rule hc) P scale).output
  have h₁ : j^k ≤ H := by
    have h₀ := h.room.size.1
    rw [TreeJet.Layout.thickness_eq N h.positive] at h₀
    exact (Nat.pow_le_pow_right h.positive (by omega : k ≤ N*4)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans h₀)
  have h₂ : 4 ≤ H := by
    have := h.room.size.1
    have := TreeJet.Layout.Room.positive (j^N)
    omega
  have ha := aligned (ρ := ρ) hy
  have hh := hv U u o h₁ (hw scale h.length H h₂) hn (TreeJet.Entry.radius_pos y h.room ha)
    (h.room.support ha) ht hD (present h hy hν q)
  have he : TreeJet.Transfer.placed (Survey.position u H) U o =
      fun i => W.obs P i ∘ StatisticalMechanics.shift (-y) :=
    funext fun i => (TreeJet.Entry.report_placed P hc hr e y i).symm
  dsimp only at hh
  erw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
