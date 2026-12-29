module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Halves
import Mathlib.Tactic.Ring

/-! # One pressure normalization for both mirror widths -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner

open UniqueCFT.Entropy
open Plate (Pose Probe)
open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


open Plate (Window Budget)

private theorem window {T : ℕ+} {d w R r q : ℕ}
    (hT : T.val = 4*q*d) (hw : (q+1)*w = q*d) (hr : r ≤ R)
    (hD : 32*R ≤ w) : Window T w R r := by
  have hlen : 4*(q+1)*w = T.val := by rw [hT,mul_assoc,hw,mul_assoc]
  refine ⟨hr,hD,?_,4*(q+1),by omega,Even.mul_right (by decide) _,hlen⟩
  rw [← hlen]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem periods {T : ℕ+} {d q : ℕ} (hT : T.val = 4*q*d) :
    2*d ∣ T.val ∧ 2*d ∣ T.val/2 := by
  constructor
  · exact ⟨2*q,by rw [hT]; ring⟩
  · have hh : T.val = 2*(2*d*q) := by rw [hT]; ring
    exact ⟨q,by omega⟩

namespace Geometry

variable {T d : ℕ+} {h D E q₁ q₂ R r n : ℕ} (g : Geometry T d h D E q₁ q₂ R)

include g

theorem x_window (hr : r ≤ R) : Window T D R r :=
  window g.x_period g.x_width hr g.x_room

theorem y_window (hr : r ≤ R) : Window T E R r :=
  window g.y_period g.y_width hr g.y_room

theorem x_period_dvd : (2*d:ℕ+).val ∣ T.val/2 := (periods g.x_period).2

theorem y_period_dvd : (Chess.period 2 h).val ∣ T.val/2 := (periods g.y_period).2

theorem budget {a : ℝ} {m : ℕ} (hm : 0 < m) (hr : 2*m ≤ R)
    (hp : Band.Price n (2*m) (2*T.val) a)
    (hcost : (T.val:ℝ) * (2*d.val) * (2*(h+1)) * (a - Flat.pressure) ≤ m) :
    Budget n (2*m) T (2*d) (Chess.period 2 h) a m := by
  have hx := g.x_margin
  have hy := g.y_margin
  refine ⟨hp,by omega,?_,?_,(periods g.x_period).1,(periods g.y_period).1,
    ⟨d.val,two_mul _⟩,⟨h+1,two_mul _⟩,?_⟩
  · change 2*m ≤ 2*d.val
    omega
  · change 2*m ≤ 2*(h+1)
    omega
  · change (T.val:ℝ) * (((2*d.val:ℕ)):ℝ) * ((2*(h+1):ℕ):ℝ) * _ ≤ _
    push_cast
    exact hcost

end Geometry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Inner
end
