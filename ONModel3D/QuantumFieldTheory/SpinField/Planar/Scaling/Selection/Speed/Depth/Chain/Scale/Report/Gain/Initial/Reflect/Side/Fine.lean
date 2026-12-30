module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Side.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Fine
import Mathlib.Tactic.Positivity

/-! The bill for one translated alarm of the earlier fine stage on either side. -/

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

theorem Link.alarm (h : Link v T p q w' w) (hT : ∀ i y b, v.κ ≤ (T i y).mass b)
    (hs : Earlier v l s f g) (hl : Leap v M l r) (hpaid : w s g ≤ U)
    (hU : v.d^v.a ≤ U) (ha : Reads (box u) a) (ht : Margin v u t)
    (hearlier : w' t a ≤ U) (hz : z ∈ box v.n)
    (hO : expect p (a ∘ Reference.shift z) ≤ v.d^(1/3:ℝ)) :
    expect p (Lift.along T (paired l f) * (a ∘ Reference.shift z)) ≤
      v.C*v.d^(1/5:ℝ)*expect q (paired l f) + v.C*v.d^(20*v.g)*Wall.decay v.b z*U^2 := by
  have h₂ := hs.read.expect_nonneg q
  have hd := v.rates.pos
  have hk := v.rates.wall
  have hfit := hl.fits ht
  cases h with
  | actual hp hq he hw hv =>
    have h₀ := charged_shift hp.repeated ha ht.inner hearlier z
    have hsplit := hv.alarm v.rates.dim v.rates.upper hk.le hd v.rates.small v.rates.gain
      v.rates.gap hz hl.large hl.below hl.short ht.small
      (Nat.zero_lt_of_lt ht.inner) hfit
    have h₁ := hs.endpoints hq.repeated hpaid
    have hd' := Wall.decay_nonneg v.b z
    exact (h₁.fine T v.free v.cuts hp hq he hw v.rates.floor v.rates.unit hT
      h₀ hfit (by positivity) (by positivity) hsplit).trans (v.rates.actual_alarm h₂ hO)
  | fixed he hv =>
    have hgap := ht.ratio.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfit) (Real.rpow_nonneg hd.le _))
    exact (hv.fine T he v.rates.floor v.rates.unit hT hs.read (ha.shift z) hgap).trans
      (v.rates.stationary_alarm h₂ hO hU hz)

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
