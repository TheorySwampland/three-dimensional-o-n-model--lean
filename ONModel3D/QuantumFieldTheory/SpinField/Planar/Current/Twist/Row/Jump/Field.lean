module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gain

/-! Transfer the price of a single physical target to a loss on
the ordinary bridge with no field. The radius at the field vertex
does not have to equal one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open NonGaussian.Bridge (response)
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (ghost level reach)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β c d ξ H K h f v : ℝ} {s t L : ℕ} {z : Site} {D : Finset Site} {y : I}
    {S : Finset I} {A B : I → Prop}

theorem gain_field (hβ : β ∈ Set.Ioc 0 betaChi) (hq : 0 ≤ q)
    (ht : 1 ≤ t) (hs : t ≤ s) (hD : (t:ℝ)^3 ≤ D.card) (hL : 6 ≤ L)
    (hc : 0 < c) (hd : 0 < d) (hH : 0 ≤ H)
    (hz : z ∈ box (2*s)) (hi : ∀ i ∈ D, i-z ∈ box (3*t)) (hF : D ⊆ box (3*s))
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hn : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hl : Good G q P β c d ξ H z D s L t y)
    (hf : Source.Field G q y S A B (level β t) (K * mean G q P D y))
    (hh : 0 ≤ h) (hv : 0 < v) (hv' : v ≤ 1) (hp : 0 < f)
    (hr : f ≤ level β t * Real.sqrt v)
    (he : ∀ x, B x → response (ghost G S hh) (Source.table q v) (some x) none ≤ f) :
    ((reach (ghost G S hh) (Source.table q v) (some y) none (Source.physical A)).toReal *
      level β s^2)^2 ≤ multiplier c d ξ H * (K*f)^2 *
      mean G q P (box (3*s)) y * chargeLoss G q P β s t D y :=
  gain_hit G q P hβ hq ht hs hD hL hc hd hH hz hi hF hξ hu hn hl ENNReal.toReal_nonneg
    ((hf h hh v hv hv' f hp hr he).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
