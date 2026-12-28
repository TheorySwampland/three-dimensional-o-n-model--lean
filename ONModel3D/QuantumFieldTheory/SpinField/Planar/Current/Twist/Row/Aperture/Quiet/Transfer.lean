module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer the axial charge ratio across a fixed number of scales
using only one small deficit. A uniform lower bound for the ordinary
axial density permits the same cancellation constant for every gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet

open Filter NonGaussian Threshold Qualification StatisticalMechanics.PhaseDiagram
open Long.Outward (inner_fraction shift_lower column_pos transferCost cancel)
open Scaling.Thermal.Length (X relative)
open Region.Sparse (critical)

variable {α H : ℝ}
local notation "ν" => XY.freeState betaChi

theorem transfer (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j)) :
    ∃ T > (0:ℝ), ∀ m : ℕ, ∃ ε > (0:ℝ), ∃ e : ℕ, ∀ i : ℕ, 1 ≤ i →
      Charge.gap ν (2^(i+e)) < ε → relative betaChi i ≤ T * relative betaChi (i+m) := by
  let ρ := 3-α/2
  have hρ : 0 ≤ ρ := by unfold ρ; linarith only [hα']
  have hr : ρ < 3 := by unfold ρ; linarith only [hα]
  obtain ⟨C,hC,hreg⟩ := Record.regular hα hα' hH hu
    (show 3-α < ρ by unfold ρ; linarith only [hα]) hr
  obtain ⟨κ,hκ,hg⟩ := Scaling.Thermal.Length.Marked.Transfer.density hα (zero_lt_one.trans_le hH)
  have ha (i : ℕ) : κ * boxDensity ν (2^i) ≤ axial ν (2^i) := (hg critical i (hu i)).1
  obtain ⟨L,δ,hL,hδ,h⟩ := inner_fraction free_at_chi hρ hr hC hκ
  obtain ⟨d,hd,hshift⟩ := shift_lower free_at_chi hκ (4*L+3)
  have hcol := column_pos L hd
  refine ⟨transferCost L d δ κ,by unfold transferCost; positivity,fun m => ?_⟩
  have hm : 0 < (2:ℕ)^m := by positivity
  obtain ⟨ε,hε,e,hh⟩ := deficit_pair_all free_at_chi hL hm hδ
    (show 0 < (d*κ)^2/2 by positivity)
  refine ⟨ε,hε,e,fun i hi hgap => ?_⟩
  have hR : 0 < (2:ℕ)^i := by positivity
  have he : Even ((2:ℕ)^i) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have hs := ha (i+m)
  rw [Nat.add_comm i m,pow_add] at hs
  obtain ⟨x,hx,y,hy,hloss⟩ := hh i hgap
  obtain ⟨E,hE,hsize,hsig⟩ := h i hi (hreg i) (ha i) y
  unfold relative
  rw [Nat.add_comm i m,pow_add]
  exact cancel free_at_chi hL hR (Nat.mul_pos hm hR) hκ hd hδ hκ (ha i) hs
    (hshift _ hR he (ha i) _ (Nat.le_mul_of_pos_left _ hm)) hx hy hE hsize hsig
    (hloss E hE hsize)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Quiet
