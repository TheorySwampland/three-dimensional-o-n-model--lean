module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Cost
import Mathlib.Tactic.Positivity

/-! Recover the forecast of the difference itself. Its support is enclosed in a common hidden region, so one screening estimate suffices for the free wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Block (region)
open Recovery.Layer.Band.Tree (combine iterate)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
open TreeJet.Thick (forecast)
open TreeJet.Elevation (height)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Sensor A 0 L} {S : Finset Site} {Q : Model (↥S → A)}
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {F G X : Observable} {z : Site} {U : Finset Site} {H : ℝ}

open Meet.Terminal (rule)
variable {T : Channel (width m) A} {hc : Meet.Mixing.Interior T}
local notation "wall" => (d * width L)
local notation "ring" => TreeJet.Layout.report m (j^N) d p
local notation "inside" => TreeJet.Layout.inner m (j^N) d p
local notation "scale" => TreeJet.Layout.depth m (j^N) d
local notation "reach" => TreeJet.Layout.reach m (j^N) d

theorem reinsert (b : Ready hν hc P N j ρ B η)
    (h : Layout.Placed m N j d p) (e : TreeJet.Entry.support T ring ⊆ S)
    (hy : dist (center 0 L p) y ≤ 10*(width L:ℝ)) (hz : Enclosed L n z inside)
    (hX : Test X C) (hC : 0 < C) (hs : DependsOn X (box n : Set Site)) :
    let W := TreeJet.Entry.sample T ring e
    let Y := relocate (z-y) X
    let f := forecast ν (atWall W P y) Y
    wallReading (freeCube wall) (W.shifted P y f - Y) wall ≤ C * exp (-((j:ℝ)^2)) := by
  intro W Y f
  obtain ⟨δ,k,n₀,hw,hv,hk,hn,_⟩ := b.accurate
  let u := TreeJet.Layout.origin m (j^N) d p
  let o := TreeJet.Layout.bias m (j^N) d L p y
  let V := (iterate (rule hc) P scale).output
  have ha : TreeJet.Layout.Aligned L d wall p y := ⟨hy,by rw [mul_comm (width L)]; omega⟩
  have h₀ : j^k ≤ reach := by
    have hh := h.room.size.1
    rw [TreeJet.Layout.thickness_eq N h.positive] at hh
    exact (Nat.pow_le_pow_right h.positive (by omega : k ≤ N*4)).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans hh)
  have h₁ : 4 ≤ reach := by
    have := h.room.size.1
    have := TreeJet.Layout.Room.positive (j^N)
    omega
  have h₂ : n₀ ≤ wall := by
    have hh := (Nat.le_mul_of_pos_left _ (width_pos m)).trans h.room.fits
    have hj : j ≤ Survey.thickness 4 (j^N) :=
      (Nat.le_self_pow (by have := h.exponent; omega : N ≠ 0) j).trans
        ((le_max_right 1 _).trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _))
    exact (by omega : n₀ ≤ d).trans (Nat.le_mul_of_pos_right _ (width_pos L))
  have ht : Test Y C := hX.comp (StatisticalMechanics.continuous_shift _).measurable
  have hh := hv V u o h₀ (hw scale h.length reach h₁) h₂ (TreeJet.Entry.radius_pos y h.room ha)
    (h.room.support ha) ht hC (hz.inside hs y)
  have he : TreeJet.Transfer.placed (Survey.position u reach) V o = atWall W P y :=
    funext fun i => (TreeJet.Entry.report_placed P hc b.repeated e y i).symm
  dsimp only at hh
  erw [he] at hh
  exact hh.2.2

theorem reinsert_sub (b : Ready hν hc P N j ρ B η)
    (h : Layout.Placed m N j d p) (e : TreeJet.Entry.support T ring ⊆ S)
    (hy : dist (center 0 L p) y ≤ 10*(width L:ℝ)) (hz : Enclosed L n z inside)
    (hn : 0 < n) (hd : 2*n ≤ wall) (hx : z-y ∈ box wall)
    (hF : Test F C) (hG : Test G B) (hC : 0 < C)
    (hs : Cube.Good n (F-G) M) (hm : 0 ≤ M)
    (hh : TreeJet.Replace.Cost H) (hH : 0 ≤ H) :
    let W := TreeJet.Entry.sample T ring e
    let f := forecast ν (atWall W P y) (relocate (z-y) F)
    let g := forecast ν (atWall W P y) (relocate (z-y) G)
    prediction (W.shifted P y f - W.shifted P y g) wall ≤
      (C+B) * exp (-((j:ℝ)^2)) + H*M := by
  intro W f g
  have h₀ : 0 < C+B := add_pos hC (zero_lt_one.trans_le b.large)
  have hi := reinsert b h e hy hz (sub_test hF hG) h₀ hs.2.1
  dsimp only at hi
  have he : forecast ν (atWall W P y) (relocate (z-y) (F-G)) = f-g :=
    sub_forecast W P y (hF.comp (StatisticalMechanics.continuous_shift (z-y)).measurable)
      (hG.comp (StatisticalMechanics.continuous_shift (z-y)).measurable)
  erw [he,W.shifted_sub] at hi
  exact free_price hh hH hn hd hx hs hm
    ((W.shifted_bounded P y f).sub (W.shifted_bounded P y g)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
