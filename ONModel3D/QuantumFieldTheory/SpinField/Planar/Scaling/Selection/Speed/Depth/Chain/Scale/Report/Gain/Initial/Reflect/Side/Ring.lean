module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Ring
import Mathlib.Tactic.Positivity

/-! A common bound for the two exceptional rings, independent of the realization of a side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band
open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (cellValue)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {β : Group3 →* Equiv.Perm A} {f g a : (Site → A) → ℝ}
    {r s l t u M R m : ℕ} {x z : Site} {U : ℝ} {v : Parameters}
    {p q : Letters A} {w w' : Price A} {T : Site → Word A M → Law A}

theorem Side.ring (h : Side v β p w) (hs : Earlier v l s f g)
    (hl : Leap v M l r) (hpaid : w s g ≤ U) (hU : v.d^v.a ≤ U)
    (ha : Reads (box R \ box r) a) (hO : expect p a ≤ v.d^(1/5:ℝ)) :
    expect p (paired l f * a) ≤
      v.C*v.d^(1/10:ℝ)*expect p (paired l f) + v.C*v.d^(20*v.g)*U^2 := by
  have h₀ : 0 < l := hl.positive
  have h₁ : 8*l ≤ width M*(8*l) := Nat.le_mul_of_pos_left _ (width_pos M)
  have h₂ := hs.read.expect_nonneg p
  have hd := v.rates.pos
  have hk := v.rates.wall
  cases h with
  | actual hp _ _ hv =>
    have ht := hv.ring v.rates.dim hk.le hd v.rates.small v.rates.low
      (by omega : 1 ≤ 8*l) hl.inner ((Nat.cast_le.mpr h₁).trans hl.ring)
    exact ((hs.endpoints hp.repeated hpaid).ring v.free v.cuts hp ha
      (h₁.trans hl.room) (by positivity) (by positivity) ht).trans
        (v.rates.actual_ring h₂ hO)
  | fixed _ _ hv =>
    have hb : 4*l+1 ≤ width M*(8*l) := by omega
    have hg : ((4*l:ℕ):ℝ)+1 ≤ v.d^v.c*r := by
      refine le_trans ?_ hl.gap
      exact_mod_cast hb
    exact (hv.ring hs.read ha hg).trans (v.rates.stationary_ring h₂ hO hU)

theorem Link.ring (h : Link v T p q w' w) (hs : Earlier v l s f g)
    (hl : Leap v M l r) (hpaid : w s g ≤ U) (hU : v.d^v.a ≤ U)
    (ha : Reads (box R \ box r) a) (hO : expect p a ≤ v.d^(1/5:ℝ)) :
    expect p (Lift.along T (paired l f) * a) ≤
      v.C*v.d^(1/10:ℝ)*expect q (paired l f) + v.C*v.d^(20*v.g)*U^2 := by
  have h₂ := hs.read.expect_nonneg q
  have hd := v.rates.pos
  have hk := v.rates.wall
  cases h with
  | actual hp hq he hw hv =>
    have ht := hv.ring v.rates.dim hk.le hd v.rates.small v.rates.low
      (Nat.mul_pos (width_pos M) (Nat.mul_pos (by decide : 0 < 8) hl.positive))
      hl.inner hl.ring
    exact ((hs.endpoints hq.repeated hpaid).fine_ring T v.free v.cuts hp hq he hw ha
      hl.room (by positivity) (by positivity) ht).trans (v.rates.actual_ring h₂ hO)
  | fixed he hv =>
    exact (hv.fine_ring T he hs.read ha hl.positive hl.gap).trans
      (v.rates.stationary_ring h₂ hO hU)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
