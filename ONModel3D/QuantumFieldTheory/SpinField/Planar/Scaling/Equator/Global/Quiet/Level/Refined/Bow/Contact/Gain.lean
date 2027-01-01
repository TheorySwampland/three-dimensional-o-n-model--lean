module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Single
import Mathlib.Tactic.Linarith

/-! Radius gain of either type of reference disk, after
subtracting the movement of its centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Set Metric
open Bow.Fan (Data Chart notch line exit)
open Latitude (widths belt)

def Margin (g : Chart) : Prop :=
  ∀ r ∈ widths, ∀ s ∈ widths, r < s →
    g.radius r + dist (g.center r) (g.center s) + (s-r)/500 < g.radius s

variable {θ d : ℝ}

theorem line_gain (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b u v : ℝ) :
    Margin (line b (exit θ d u b) (exit θ d v (b+π))) := by
  intro r hr s hs he
  have h := Data.mk ht hd hr
  have k := Data.mk ht hd hs
  dsimp only [line]
  rw [Fan.dist_line,← lt_sub_iff_add_lt,← lt_sub_iff_add_lt',abs_lt]
  constructor <;> linarith only [advance h k he u b,advance h k he v (b+π)]

theorem notch_gain (ht : θ ∈ belt) (hd : d ∈ Ioc 0 (1/1000)) (b t : ℝ) (a : ℝ → ℝ) :
    Margin (notch θ d b t a) := by
  intro r hr s hs he
  have h := Data.mk ht hd hr
  have k := Data.mk ht hd hs
  dsimp only [notch]
  linarith only [h.travel k he b,(h.increase k he).1,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
