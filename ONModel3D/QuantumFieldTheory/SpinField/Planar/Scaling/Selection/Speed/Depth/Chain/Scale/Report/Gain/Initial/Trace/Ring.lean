module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The number of lattice sites in the annulus costs its area times thickness, with rounding accounted for on both boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real

variable {r l : ℕ} {Y V y v d : ℝ}

def band (y v d : ℝ) : Finset Site :=
  box (⌊d^(-y)⌋₊+4*⌊d^(-v)⌋₊) \ box ⌊d^(-y)⌋₊

private theorem surface (hY : 1 ≤ Y) (hV : V ≤ Y) (hr : (r:ℝ) ≤ Y) (hl : (l:ℝ) ≤ V) :
    ((box (r+4*l) \ box r).card:ℝ) ≤ 10000*(Y^2*V) := by
  have h₀ : box r ⊆ box (r+4*l) := Critical.Cut.box_subset (Nat.le_add_right _ _)
  rw [card_sdiff_of_subset h₀,Nat.cast_sub (card_le_card h₀),box_card,box_card]
  push_cast
  let u := 2*((r:ℝ)+4*l)+1
  let t := 2*(r:ℝ)+1
  have hu : u ≤ 11*Y := by unfold u; linarith only [hY,hV,hr,hl]
  have ht : t ≤ 11*Y := by unfold t; linarith only [hY,hr]
  have hu₀ : 0 ≤ u := by unfold u; positivity
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have hV₀ := (Nat.cast_nonneg _).trans hl
  have hh : u^2+u*t+t^2 ≤ (11*Y)^2+(11*Y)*(11*Y)+(11*Y)^2 :=
    add_le_add (add_le_add (pow_le_pow_left₀ hu₀ hu 2) (mul_le_mul hu ht ht₀ (hu₀.trans hu)))
      (pow_le_pow_left₀ ht₀ ht 2)
  calc
    u^3 - t^3 = 8*(l:ℝ)*(u^2+u*t+t^2) := by unfold u t; ring
    _ ≤ 8*V*((11*Y)^2+(11*Y)*(11*Y)+(11*Y)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num)) hh (by positivity) (by positivity)
    _ = 2904*(Y^2*V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem band_small (hd : 0 < d) (hd' : d ≤ 1) (hy : y ≤ 1/30) (hv : v ≤ y) :
    band y v d ⊆ box (outer d) := by
  have hr := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_ge hd hd' (neg_le_neg hy))
  have hl := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_ge hd hd' (neg_le_neg hv))
  refine sdiff_subset.trans (Critical.Cut.box_subset ?_)
  unfold outer
  omega

theorem band_size (hd : 0 < d) (hd' : d ≤ 1) (hy : 0 < y) (hv : v ≤ y) :
    ((band y v d).card:ℝ) ≤ 10000*d^(-(2*y+v)) := by
  have hY := one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (neg_nonpos.mpr hy.le)
  have hV := rpow_le_rpow_of_exponent_ge hd hd' (neg_le_neg hv)
  refine (surface hY hV (Nat.floor_le (rpow_nonneg hd.le _))
    (Nat.floor_le (rpow_nonneg hd.le _))).trans_eq ?_
  rw [← rpow_mul_natCast hd.le,← rpow_add hd]
  push_cast
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
