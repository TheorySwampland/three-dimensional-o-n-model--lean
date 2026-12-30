module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A logarithmic collar lets every history pay by the number of sites requested. The same estimate covers small boxes and thin annuli. -/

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
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real

def outer (d : ℝ) : ℕ := 8*⌊d^(-(1/30:ℝ))⌋₊

def volume (n : ℕ) : ℕ := (2*n+1)^3

def radius (m t h : ℕ) : ℕ := combine h m + (2*(t*h)+1)

def factor (t h : ℕ) : ℕ := volume (2*(t*h))

def length (t h : ℕ) (W : Finset Site) : ℕ := 1+h*(t*(W.card*factor t h))

variable {t h n m : ℕ} {d X Q : ℝ} {W : Finset Site}

theorem outer_size (hd : 0 < d) (hd' : d ≤ 1) :
    ((box (outer d)).card:ℝ) ≤ 10000*d^(-(1/10:ℝ)) := by
  have hu := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (by norm_num : -(1/30:ℝ) ≤ 0)
  have hl := Nat.floor_le (Real.rpow_nonneg hd.le (-(1/30:ℝ)))
  rw [box_card,outer]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ 17*d^(-(1/30:ℝ)) by linarith only [hl,hu]) _).trans ?_
  rw [mul_pow,← Real.rpow_mul_natCast hd.le,show -(1/30:ℝ)*(↑(3:ℕ)) = -(1/10:ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hd.le _)

theorem box_size (n : ℕ) : ((box n).card:ℝ) ≤ 10000*(1+(n:ℝ))^3 := by
  rw [box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+1 ≤ 2*(1+n) by linarith) _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

structure Frame (t n h : ℕ) (d Q : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  reaches : outer d ≤ 2^h
  radius : (n:ℝ) ≤ Q
  volume : (Trace.volume n:ℝ) ≤ Q
  count : 1+(h:ℝ)*t ≤ Q
  cost : 1+(h:ℝ)*(t*(10000*(factor t h:ℝ))) ≤ Q
  cap : 10000*(factor t h:ℝ)*d^(1/90:ℝ) ≤ 1
  margin : (h:ℝ)*t*d ≤ 1

namespace Frame
variable (a : Frame t n h d Q)
include a

theorem fits (hW : W ⊆ box (outer d)) :
    ((W.card*factor t h:ℕ):ℝ) ≤ d^(-(1/9:ℝ)) := by
  have hw := (Nat.cast_le.mpr (card_le_card hW)).trans (outer_size a.pos a.small)
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)).trans ?_
  calc
    _ = (10000*(factor t h:ℝ)*d^(1/90:ℝ))*d^(-(1/9:ℝ)) := by
      rw [mul_assoc (10000*(factor t h:ℝ)),← Real.rpow_add a.pos,
        show (1/90:ℝ) + -(1/9) = -(1/10) by norm_num]
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg a.pos.le _) a.cap

theorem bill (hX : 1 ≤ X) (hw : (W.card:ℝ) ≤ 10000*X) :
    (length t h W:ℝ) ≤ Q*X := by
  unfold length
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  calc
    _ ≤ X + (h:ℝ)*(t*((10000*X)*(factor t h:ℝ))) := add_le_add hX
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = (1+(h:ℝ)*(t*(10000*(factor t h:ℝ))))*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a.cost (zero_le_one.trans hX)

theorem badges {k : ℕ} (hX : 1 ≤ X) (hk : (k:ℝ) ≤ X) :
    ((1+h*(t*k):ℕ):ℝ) ≤ Q*X := by
  push_cast
  calc
    _ ≤ X + (h:ℝ)*(t*X) := add_le_add hX
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    _ = (1+(h:ℝ)*t)*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a.count (zero_le_one.trans hX)

theorem budget {s : ℝ} : (h:ℝ)*(t*(d^(s+1))) ≤ d^s := by
  rw [Real.rpow_add a.pos,Real.rpow_one,mul_comm (d^s)]
  simpa only [mul_assoc] using mul_le_of_le_one_left (Real.rpow_nonneg a.pos.le s) a.margin

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
