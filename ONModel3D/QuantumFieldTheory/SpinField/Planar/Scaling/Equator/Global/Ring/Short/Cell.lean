module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Short.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Short.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Nine.Definition
import Mathlib.Tactic.Linarith

/-! # One step in a partition of the short test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump
open Arm.Slot (charge)
open Reach

variable {S : Finset Sweep.Site → ℝ} {b w l m h K : ℝ}

open Grid
variable {t T : ℝ}

private theorem vertical {y : ℝ} (hh : 0 < h)
    (hc : |y| < 3*h/2)
    (ha : -(w/2) = t-h/2 ∨ -(w/2) ≤ t-3*h/2)
    (hb : w/2 = t+h/2 ∨ t+3*h/2 ≤ w/2) :
    ((-(w/2) ≤ t-3*h/2 ∨ -(h/2) < y) ∧ (t+3*h/2 ≤ w/2 ∨ y < h/2) ↔
      |t+y| < w/2) ∧
    (y < -(h/2) ∧ -(w/2) ≤ t-3*h/2 ↔ -(w/2) < t+y ∧ t+y < t-h/2) := by
  rw [abs_lt] at hc
  rw [abs_lt]
  grind

theorem piece (hs : StripEntropy S b) (he : ExteriorMonotone S) (h9 : Nine S 2 K)
    (hm : 0 < m) (hh : 0 < h) (hmh : m ≤ 2*h) (hhm : h ≤ m) (hl : m ≤ l)
    (ha : -(w/2) = t-h/2 ∨ -(w/2) ≤ t-3*h/2)
    (hb : w/2 = t+h/2 ∨ t+3*h/2 ≤ w/2) (T : ℝ) :
    charge S (row m (-(w/2)) (t+h/2) \ row m (-(w/2)) (t-h/2))
      (block w (-l) 0 ∪ row m (-(w/2)) (t-h/2)) (block w (-l-T) (-l)) ≤ K := by
  let p := fun z : ℂ => Complex.mk (m/2) t + z
  have hp : Front.Rigid p := ⟨Complex.mk (m/2) t,1,fun z => by simp [p]⟩
  let f := colour (-(w/2) ≤ t-3*h/2) (t+3*h/2 ≤ w/2)
  have hblank : ¬ f 0 0 := blank _ _
  refine (local_price hs he hp ((window_row ..).sdiff (window_row ..))
    ((Reach.window_block ..).union (window_row ..)) (Reach.window_block ..)
    (window_center m h) (window_center (3*m) (3*h)) (window_cells m h f) ?_
    (fun _ hz => ⟨hz.1,hz.2.1⟩) (disjoint_center _ _ hblank) ?_ ?_ ?_).trans
      (h9 m h hm hh hmh (by linarith) f hblank)
  · intro z hz
    exact ⟨by linarith only [hm,hz.1],by linarith only [hh,hz.2]⟩
  · rintro z hz hfar
    have hd : m/2+z.re < -l := hfar.2.1
    linarith only [hl,hd,(abs_lt.mp hz.1).1]
  · filter_upwards [Flat.Force.avoid_re (-(m/2)),Front.avoid_im (-(h/2))] with z hx hy
    simp only [Grid.center,mem_ofPred_eq,abs_lt,p,Complex.add_im,Complex.add_re,Set.mem_sdiff,row]
    grind
  filter_upwards [Flat.Force.avoid_re (-(m/2)),Flat.Force.avoid_re (m/2),
    Front.avoid_im (-(h/2)),Front.avoid_im (h/2)] with z h₁ h₂ h₃ h₄
  intro hz
  unfold f
  rw [mask hz h₁ h₂ h₃ h₄]
  obtain ⟨hy,hy'⟩ := vertical hh hz.2 ha hb
  rw [hy,hy']
  have hx := abs_lt.mp hz.1
  simp only [mem_union,Reach.block,row,mem_ofPred_eq,p,Complex.add_im,Complex.add_re,abs_lt]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Short
end
