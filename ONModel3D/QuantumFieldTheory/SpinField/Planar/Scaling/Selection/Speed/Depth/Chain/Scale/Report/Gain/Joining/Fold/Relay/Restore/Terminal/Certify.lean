module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Tariff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Apply the common tariff to any input whose actual observation is the calibrated mark at its own lattice center. Only the endpoint geometry and the calibration distance depend on the layer. -/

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

open Recovery.Layer.Band.Tree (combine width_combine)
open QFTInfra.Foundation (Point radius)
open Layout (point mesh)
open Stress (position)
variable {v : Point 2}

open TreeJet.Elevation (height price)
variable {ψ : RealTest} {e : Tag.Gain} {ξ κ : ℝ}

open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
variable {A I : Type} [Fintype A] [Fintype I] [MeasurableSpace A] [MeasurableSingletonClass A]
    {a₀ : Tariff hν ψ e ξ κ ρ} {T : Channel (width m) (A × Tag.Bits)}
    {hc : Meet.Mixing.Interior T} {U : Sensor (A × Tag.Bits) 0 l}
    {P : Sensor (A × Tag.Bits) 0 L} {S : Finset Site}
    {Q : Model (↥S → A × Tag.Bits)} {V : Kernel (↥S → A × Tag.Bits) I}
    {z : Site} {i : Fin 2}

local notation "t" => Layout.diameter ρ τ r
local notation "scale" => height L t
local notation "wall" => (t * width L)
local notation "label" => Layout.mark p τ r v i
local notation "ring" => TreeJet.Layout.sensor m N ρ j label
local notation "inside" => TreeJet.Layout.central m N ρ j label

theorem certify (ha : a₀.Late m j τ)
    (b : Ready hν hc P N j ρ C η) (hq : Measured P ν Q)
    (h : Layout.Zone m N j p R ρ τ r) (hx : radius v ≤ 4)
    (he : TreeJet.Entry.support T ring ⊆ S)
    (hy : dist (center 0 L (point p r v)) y ≤ 10*(width L:ℝ))
    (hs : |q.val⁻¹ / width L - (Layout.height τ r:ℝ)| ≤ 2)
    (hw : width l ≤ width m * width L)
    (hu : |q.val⁻¹ / width l - (D:ℝ)| ≤ 2)
    (hz : dist (center 0 L (point p r v)) z ≤ 10*(width m:ℝ)*width L)
    (hm : y-z ∈ box (10*width l))
    (hl : a₀.L₀ ≤ l) (hp : Chain.Admissible ν ψ e ξ κ U) (hv : V.Uses ↑inside)
    (f : I → ℝ) (hf : V.value P f = relocate z (raw ν U D i)) :
    let W := TreeJet.Entry.sample T ring he
    Comparison P Q W y wall (Q.average W V f) (reading hν P he q y) a₀.B
      (a₀.total C * r.val^(-a₀.β)) := by
  intro W
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ha.at_zone h
  have hr := ranges h h₂ hw hs hu
  have hi := a₀.estimate U hl hp h₀ hr (y-z) hm i
  have hd : 320 ≤ t := (Nat.le_mul_of_pos_right 320 (width_pos m)).trans (reserve h)
  have hh := (smaller (d := 2) h₁ (by simpa using h₁) hr.wide).2
  have hh' : scale ≤ wall := Nat.mul_le_mul_right _ (Nat.div_le_self ..)
  have hx' : z-y ∈ box wall := by
    have hv₁ := Critical.Cut.box_subset (by omega : 10*width l ≤ wall) hm
    rw [mem_box_norm,norm_sub_rev,← mem_box_norm]
    exact hv₁
  have hy' : dist (center 0 L (point p r v)) y ≤ 10*(width m:ℝ)*width L :=
    hy.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (Nat.one_le_cast.mpr (width_pos m))) (Nat.cast_nonneg _))
  have hY : Test (predict scale (trueLeg hν q (y-z) i)) C := by
    obtain ⟨hx₀,hx₁⟩ := Restore.size (a := label) h.unit_le hd hs
    exact b.uniform (q := q) (strength hd L) (Critical.Cut.box_subset (by omega) hm) hx₀ hx₁ i
  have hX : IsBoundedObservable (raw ν U D i) :=
    (IsBoundedObservable.of_continuous (hp.1.vector.continuous i)).smul _
  have hB := a₀.cap
  have hC := b.large
  have hpow : 0 ≤ r.val^(-a₀.β) := Real.rpow_nonneg r.property.le _
  refine (compare (a := label) b hq (h.foot hx) he hy
    (enclosed h.leg_room (reserve h) hz) (enclosed h.leg_room (reserve h) hy') hx' hv f hf hX
    hi.bound (zero_lt_one.trans_le hB) hY hi.cost (by positivity)
    a₀.full (zero_le_one.trans a₀.first) a₀.free a₀.second.le).enlarge le_rfl ?_
  unfold Tariff.total
  exact (add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ a₀.B+C)) le_rfl)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
