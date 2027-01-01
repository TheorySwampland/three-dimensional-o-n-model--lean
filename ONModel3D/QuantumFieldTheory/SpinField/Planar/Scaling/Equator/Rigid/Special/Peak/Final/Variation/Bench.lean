module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Capacity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Collect the scales and the two actual scalar preparations.
The rough bounds are independent of the order chosen for interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile (codim)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Series raw Segment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {A B C R H K r M : ℝ}
    {F : Frame} {f g u ω b : Point 2 → ℝ} {P : Pricing F.ν B}
    {J : (Point 2 → ℝ) → ℝ → ℝ}

open Equator.Quiet.Profile.Transport
variable {a : Velocity}
open Equator.Quiet.Profile.Price (Hole)
open Source.Lattice (Window)
open Source.Expansion (Posted Mark Family)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {X : ℝ} {w : Window} {q : Hole} {z : Site}

structure Arm (F : Frame) {B : ℝ} (P : Pricing F.ν B) (r X : ℝ) : Prop where
  ready : F.Ready P r
  count : Power X 20 |F.count r - 3|
  guard : ∀ z : Site, ∃ q : Hole, q.x = z ∧ q.value = shift z F.A ∧
    F.Fits q r ∧ Power X 20 (P.A*q.charge)

structure Bench (F : Frame) {B : ℝ} (P : Pricing F.ν B)
    (R H A C X M : ℝ) (n : ℕ) (f g ω b : Point 2 → ℝ) : Prop where
  graph : Graph F.ν B C
  segment : Segment F f g B M
  positive : 0 < M
  uniform : Uniform F.ν (n+1) A
  base : Stem R H f
  tangent : Stem R H g
  optical : Continuous ω
  direction : Continuous b
  bound : ∀ x, |b x| ≤ 1
  room : 1 ≤ R
  radius : Power X 1 R
  height : Power X 1 H
  coefficient : Power X 1 A
  order : Power X 1 ((n+1 : ℕ):ℝ)
  volume : Power X 1 C
  point : Power X 1 P.L
  sensor : Power X 6 ((F.ρ^3)⁻¹)

namespace Bench

variable (h : Bench F P R H A C X M n f g ω b)
include h

theorem large : 2000 ≤ X := h.radius.large

theorem signalPrice : Power X 20 (Source.Expansion.sensorPrice F (P.L+1)) :=
  (h.sensor.mul (h.point.add (Power.const h.large zero_le_one (by norm_num)))).weaken
    (by decide)

theorem roomPrice : Power X 4 (volumeFee R 1) := by
  rw [volumeFee,mul_one]
  exact (Power.const h.large (by norm_num) (by norm_num)).mul (h.radius.pow 3)

theorem directPrice : Power X 6 (fieldCost R C) :=
  h.roomPrice.mul (h.volume.add h.volume)

theorem sensorPrice : Power X 13 (sensorCost F P R C) :=
  (h.sensor.mul h.roomPrice).mul (h.point.add (h.volume.add h.volume))

theorem variationPrice (hk : Power X 27 K) :
    Power X 40 (variationCost R A n K H) := by
  have hm : Power X 4 (H*motion R) :=
    h.height.mul ((Power.const h.large (by norm_num) (by norm_num)).mul (h.radius.pow 2))
  have ht := hk.mul hm
  have hs : Power X 34 (fee A n K (H*motion R)) :=
    (h.order.add (Power.const h.large (by norm_num) (by norm_num))).mul
      (hk.mul (h.coefficient.mul hm))
  exact ((ht.add ht).add (hs.add hs)).weaken (by decide)

theorem read (hk : Power X 27 K) (hj : Reader R (K*M) J) (hv : Motion R a) :
    Jet (n+1) (X^40) (fun t =>
      J (Ward.variation F a (affine f g t) (affine ω b t)) t / M) := by
  apply (h.variationPrice hk).jet
  exact (hj.variation h.segment.free h.uniform h.optical h.direction h.bound h.base h.tangent
    hv).divide h.positive (by unfold variationCost fee; ring)

end Bench

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
