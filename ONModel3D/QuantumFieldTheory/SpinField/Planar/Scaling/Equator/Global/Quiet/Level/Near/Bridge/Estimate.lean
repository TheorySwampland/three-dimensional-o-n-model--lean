module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mass.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed strength, the two front hemisphere errors are estimated
separately and the two reflected errors are estimated together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge

open Critical Critical.Interaction Filter Real Set MeasureTheory NonGaussian
open Collision (State)
open Split (flux)
open Collar (Setup shape leak singleLoss pairLoss upper)
open Mass (cost frontCost backCost)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ a κ c l T m s ε C r L K : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "d" => (3-Δ)
local notation "A" => upper d κ T
local notation "V" => Split.Reading u₀ A T
local notation "P₀" => Band.pressure u₀ A

def price (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ) (K κ T s ε C r L : ℝ) :=
  let p := Band.pressure hu (upper (3-Δ) κ T)
  let E := leak hu κ T ε C
  let E₁ := singleLoss hu κ T s ε C
  let E₂ := pairLoss hu κ T s ε C r L
  let Z := Mass.cost K T s ε p
  2 * (2*Z + frontCost K T E) + (4*Z + backCost K T s E E₁ E₂ p)

theorem probe_small {hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ}
    (h : Setup hu κ l T m s ε C r L) (hm : 2 ≤ m) : ε ≤ 1 :=
  (le_of_mul_le_mul_left (h.fit.trans (by rw [mul_one]; exact hm)) h.scale)

include hc in
theorem front (h : Setup u₀ κ l T m s ε C r L) (hm : 2 ≤ m)
    (hu : Seam.Uniform d κ K) (hcos : |c| ≤ κ)
    (v : V (bridge d c s)) (w : V (cap d c)) :
    |flux v - flux w| ≤ 2*Mass.cost K T s ε P₀ + frontCost K T (leak u₀ κ T ε C) := by
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hs : s ≤ 1 := by linarith only [h.thin]
  have he := probe_small h hm
  have hv := Mass.smooth h.dim hu.pos h.width hs h.source h.probe he
    (hu.front hcos h.width hs) (Radial.regular_bridge (hcos.trans_lt h.angle) _ _) v
  have hw := Mass.smooth h.dim hu.pos h.width hs h.source h.probe he
    (hu.cap hcos h.width hs) (Radial.regular_cap (hcos.trans_lt h.angle) _) w
  exact Mass.front hu.pos h.source h.width h.leak_nonneg (hu.cap hcos h.width hs) v w hv hw
    (fun _ hx => Collar.front hc hr h hcos hx v w)

include hc hz in
theorem back (h : Setup u₀ κ l T m s ε C r L) (hm : 2 ≤ m)
    (hu : Seam.Uniform d κ K) (hcos : |c| ≤ κ)
    (v : V (shape d c s)) (v' : V (shape d (-c) s)) (w : V (cap d 0)) :
    |flux v + flux v' - 2 * flux w| ≤ 4*Mass.cost K T s ε P₀ +
      backCost K T s (leak u₀ κ T ε C) (singleLoss u₀ κ T s ε C)
        (pairLoss u₀ κ T s ε C r L) P₀ := by
  have hs : s ≤ 1 := by linarith only [h.thin]
  have he := probe_small h hm
  have hv {b : ℝ} (hb : |b| ≤ κ) (v : V (shape d b s)) : Mass.Smooth K s ε v :=
    Mass.smooth h.dim hu.pos h.width hs h.source h.probe he
      (hu.reflected hb h.width hs) (Radial.regular_bridge (hb.trans_lt h.angle) _ _).reverse v
  have h₀ : |(0:ℝ)| ≤ κ := abs_zero.trans_le ((abs_nonneg _).trans hcos)
  have hw := Mass.smooth h.dim hu.pos h.width hs h.source h.probe he
    (hu.cap h₀ h.width hs) (Radial.regular_cap (h₀.trans_lt h.angle) _) w
  exact Mass.back hu hcos h.width h.thin h.source h.probe h.leak_nonneg v v' w
    (hv hcos v) (hv ((abs_neg _).trans_le hcos) v') hw
    (Collar.profiles hν hS hp hQ hd hc hz h hcos v v' w)

include hc hz in
theorem estimate (h : Setup u₀ κ l T m s ε C r L) (hm : 2 ≤ m)
    (hu : Seam.Uniform d κ K) (hcos : |c| ≤ κ)
    (v : V (bridge d c s)) (v' : V (bridge d (-c) s))
    (w : V (shape d c s)) (w' : V (shape d (-c) s))
    (q : V (cap d c)) (q' : V (cap d (-c))) (q₀ : V (cap d 0)) :
    |flux v - flux w + (flux v' - flux w') - (flux q + flux q' - 2 * flux q₀)| ≤
      price u₀ K κ T s ε C r L := by
  have h₁ := front hν hS hp hQ hd hc h hm hu hcos v q
  have h₂ := front hν hS hp hQ hd hc h hm hu ((abs_neg _).trans_le hcos) v' q'
  have h₃ := back hν hS hp hQ hd hc hz h hm hu hcos w w' q₀
  have hj := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [← two_mul] at hj
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans (add_le_add hj h₃))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Bridge
end
