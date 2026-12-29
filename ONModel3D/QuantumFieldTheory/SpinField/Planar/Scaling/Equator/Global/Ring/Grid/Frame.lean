module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Ring.Grid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.SlitData
import Mathlib.Tactic.Linarith

/-! The colour on the two sides of a crossing assigns its inward unit
normal. In its own frame every crossing has the same upper half-plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid

open Rim Set
open scoped Classical

variable {s w h : ℝ} {b : ℤ → ℤ → Prop}

def sign (p : ℤ → Prop) (e : Bool) : ℝ := if decide (p 0) = e then -1 else 1

def axis (b : ℤ → ℤ → Prop) (t : Tag) : ℂ :=
  let a : ℂ := sign (row b t) t.2.2
  if t.1 then a else a*Complex.I

theorem unit_axis (b : ℤ → ℤ → Prop) (t : Tag) : ‖axis b t‖ = 1 := by
  have hs : |sign (row b t) t.2.2| = 1 := by
    rw [sign]
    split <;> norm_num
  unfold axis
  split <;> simp [hs]

private theorem side (hs : 0 < s) (hw : s ≤ w) {x : ℝ} {i : Bool}
    (hx : |x - (mark i:ℝ)*w| < 2*ρ*s) :
    |x - (mark i:ℝ)*w| < w/4 ∧ w/2 < |x| ∧ |x| < 3*w/2 := by
  have hm := mark_abs (hs.trans_le hw) i
  have hu := abs_sub_abs_le_abs_sub x ((mark i:ℝ)*w)
  have hv := abs_sub_abs_le_abs_sub ((mark i:ℝ)*w) x
  rw [abs_sub_comm] at hv
  unfold ρ at hx
  constructor
  · linarith only [hx,hs,hw]
  constructor <;> linarith only [hm,hu,hv,hx,hs,hw]

private theorem half (hs : 0 < s) (hw : s ≤ w) {x : ℝ} {i : Bool}
    (hx : |x - (mark i:ℝ)*w/2| < 2*ρ*s) :
    |x - (mark i:ℝ)*w/2| < w/4 ∧ |x| < 3*w/2 := by
  have hu := abs_sub_abs_le_abs_sub x ((mark i:ℝ)*w/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),mark_abs (hs.trans_le hw)] at hu
  unfold ρ at hx
  constructor <;> linarith only [hu,hx,hs,hw]

theorem local_frame (hs : 0 < s) (hw : s ≤ w) (hh : s ≤ h) (t : Key b)
    (z : ℂ) (hz : ‖z-point w h t.val‖ < 2*ρ*s) :
    (z ∈ cells w h b ↔ 0 < ((z-point w h t.val)*axis b t.val).im) ∧
      z ∉ center w h ∪ (center (3*w) (3*h))ᶜ := by
  have hr := (Complex.abs_re_le_norm _).trans_lt hz
  have hi := (Complex.abs_im_le_norm _).trans_lt hz
  rcases t with ⟨⟨a,i,e⟩,ht⟩
  cases a
  · obtain ⟨hx,hx'⟩ := half hs hw (i := e) (x := z.re) hr
    obtain ⟨hy,hy',hy''⟩ := side hs hh (i := i) (x := z.im) hi
    change turn (fun j => b j (mark i)) e at ht
    refine ⟨?_,fun h => h.elim (fun h' => (hy'.not_ge h'.2.le))
      (fun h' => h' ⟨hx',hy''⟩)⟩
    rw [mem_v (hs.trans_le hh) (mark_eq i) hy hx',face (hs.trans_le hw) hx ht]
    simp [point,axis,row,sign,mul_comm]
  · obtain ⟨hx,hx',hx''⟩ := side hs hw (i := i) (x := z.re) hr
    obtain ⟨hy,hy'⟩ := half hs hh (i := e) (x := z.im) hi
    change turn (b (mark i)) e at ht
    refine ⟨?_,fun h => h.elim (fun h' => hx'.not_ge h'.1.le)
      (fun h' => h' ⟨hx'',hy'⟩)⟩
    rw [mem_u (hs.trans_le hw) (mark_eq i) hx hy',face (hs.trans_le hh) hy ht]
    simp [point,axis,row,sign,mul_comm]

def port (hs : 0 < s) (hw : s ≤ w) (hh : s ≤ h) (t : Key b) :
    Port s (center w h) (cells w h b) (center (3*w) (3*h))ᶜ where
  p := point w h t.val
  e := axis b t.val
  unit := unit_axis b t.val
  localC z hz := (local_frame hs hw hh t z hz).1
  localAT z hz := (local_frame hs hw hh t z hz).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Ring.Grid
end
