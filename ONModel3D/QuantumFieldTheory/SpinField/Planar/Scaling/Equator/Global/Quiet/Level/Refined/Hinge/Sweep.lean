module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Drawn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Side
import Mathlib.Tactic.Linarith

/-! The two great-circle arms lie on opposite sides of the central diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge

open Set Metric Real Filter
open Bow (Readout)
open Bow.Fan
open Latitude (belt widths)
open Congruence (Aim)
open scoped Topology

variable {θ d r s C : ℝ}

private theorem guide_twice (k : Data θ d r) {h : ℝ} (hd : d ≤ h) (hc : 50000 ≤ C) :
    Rim C h ((circle θ).center r) ((circle θ).start r) ((circle θ).finish r)
      ((circle θ).radius r) (Bow.arm (θ,r) d π) (Bow.arm (θ,r) d 0) := by
  have hg := circle_guide k.base
  have hp : 0 < base θ r := by linarith only [(base_range k.base k.radius).1]
  have hs (x : ℂ) : x ∈ side ((circle θ).center r) ((circle θ).start r)
      ((circle θ).finish r) ↔ 0 < across x (π/2) :=
    line_side (p := base θ) (q := base θ) hp hp _ _
  have hl (x : ℂ) :
      40*d*reach ((circle θ).start r) ((circle θ).finish r) x ≤
      C*h*reach ((circle θ).start r) ((circle θ).finish r) x :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [hc]) hd k.turn.1.le
      (by linarith only [hc])) (reach_nonneg ..)
  have hb : 1/20 ≤ base θ r := by linarith only [(base_range k.base k.radius).1]
  refine ⟨hg.bound r k.radius,hg.size r k.radius,hg.near r k.radius,hg.far r k.radius,
    hg.proper r k.radius,?_,?_,?_,?_⟩
  · rintro x ⟨hx,hy⟩
    have ha := Or.resolve_right hx (fun h => hy (.inr h))
    have hb : x ∉ Bow.cap (θ,r) d 0 := fun h => hy (.inl h)
    rw [hs]
    refine Bow.Fan.compare (b := π/2) (v := π/2) k ⟨(half_pos pi_pos).le,half_le_self pi_pos.le⟩ ?_ ?_
    · rwa [add_halves]
    rwa [sub_self]
  · rintro x ⟨hx,hy⟩ hh
    have ha := Or.resolve_right hx (fun h => hy (.inr h))
    have hb : x ∉ Bow.cap (θ,r) d π := fun h => hy (.inl h)
    have hm := reflected θ d r (π/2) (π/2) x
    rw [add_halves,sub_self,sin_pi_div_two] at hm
    unfold score at hm
    have hh' := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) k.offset_bounds.1) ((hs x).mp hh)
    linarith only [hm,hh',(k.mem 0).mp ha,not_lt.mp (mt (k.mem π).mpr hb)]

  · rintro x (hx|hx) <;> rw [circle_center,circle_radius]
    · exact ((rim_window k sin_pi).high hb k.turn.1.le hx).trans (hl x)
    exact ((rim_window k sin_zero).high hb k.turn.1.le hx).trans (hl x)
  intro x hx
  rw [circle_center,circle_radius]
  by_cases hm : x ∈ Bow.arm (θ,r) d π
  · exact ((rim_window k sin_zero).low hb k.turn.1.le (fun h => hx ⟨hm,h⟩)).trans (hl x)
  exact ((rim_window k sin_pi).low hb k.turn.1.le hm).trans (hl x)

theorem sweep (ht : θ ∈ belt) (hd : d ∈ Ioc (0:ℝ) (1/1000))
    {h : ℝ} (hh : d ≤ h) (hc : 50000 ≤ C) :
    Sweep C h (fun r => Bow.arm (θ,r) d π) (fun r => Bow.arm (θ,r) d 0) (circle θ) := by
  have hg := circle_guide ht
  refine ⟨(single ht hd π).union (base_sheet ht),(single ht hd 0).union (base_sheet ht),
    hg.center.mono hc,hg.start.mono hc,hg.finish.mono hc,hg.radius.mono hc,hg.nested,
    fun _ hr => guide_twice ⟨ht,hd,hr⟩ hh hc,?_⟩
  intro r hr s hs x hx hlt
  have k : Data θ d r := ⟨ht,hd,hr⟩
  have he := reach_nonneg ((circle θ).start r) ((circle θ).finish r) x
  have hu := mul_nonneg hd.1.le he
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul hc hh hd.1.le
    (by linarith only [hc])) he
  have hn : r < s := by linarith only [hm,hu,hlt]

  have hb : 1/20 ≤ base θ r := by linarith only [(base_range ht hr).1]
  have hw : x ∈ Bow.cap (θ,s) 0 0 := by
    rw [base_disk ht hs,mem_ball]
    have hl := (base_advance ht hr hs hn).1
    rcases hx with hx|hx
    · linarith only [(rim_window k sin_pi).high hb hd.1.le hx,hm,hu,hlt,hl]
    linarith only [(rim_window k sin_zero).high hb hd.1.le hx,hm,hu,hlt,hl]
  exact ⟨.inr hw,.inr hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
