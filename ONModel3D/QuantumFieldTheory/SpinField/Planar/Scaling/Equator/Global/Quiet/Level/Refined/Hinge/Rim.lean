module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Triple
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a union with the central disk, the tipped disk lies inside at the two contacts. -/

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

def circle (θ : ℝ) := line (π/2) (base θ) (base θ)

theorem circle_center (θ r : ℝ) : (circle θ).center r = 0 := by
  simp [circle,line]

theorem circle_radius (θ r : ℝ) : (circle θ).radius r = base θ r := by
  simp only [circle,line]
  ring

theorem circle_guide (ht : θ ∈ belt) : Guide (circle θ) :=
  guide (base_growing ht) (base_growing ht) _

private theorem edge_high (k : Data θ d r) {x p : ℂ} {u : ℝ}
    (hu : sin u = 0) (hp : dist p 0 = base θ r) (hx : p.re = 0)
    (he : x ∈ Bow.cap (θ,r) d u) :
    0 < power 0 (base θ r) x + 2*d*dist x p := by
  have hz : p ∉ Bow.cap (θ,r) 0 0 := by
    rw [base_disk k.base k.radius,mem_ball,hp]
    exact lt_irrefl _
  have hw : p ∉ Bow.cap (θ,r) d u := by
    let w := Level.orbit (θ,r) • p
    have hw' : w.re = 0 := by unfold w; rw [Complex.smul_re,hx,smul_zero]
    have ha : Latitude.height 0 0 w ≤ cos r := not_lt.mp hz
    have hb : Latitude.height d u w = cos d * Latitude.height 0 0 w := by
      simp only [Latitude.height,hw',hu,sin_zero,cos_zero]
      ring
    change ¬ cos r < Latitude.height d u w
    rw [hb]
    exact not_lt.mpr ((mul_le_mul_of_nonneg_left ha (by linarith only [k.cosine])).trans
      (mul_le_of_le_one_left (by linarith only [Aim.cos_width k.radius]) (cos_le_one _)))
  have hm : dist (post θ d u r) 0 ≤ d := by rw [dist_zero_right,k.norm]; exact k.gap.2
  have hh := abs_le.mp (power_compare hp hm (Bow.Fan.size θ d r) x)
  linarith only [(k.mem u).mp he,not_lt.mp (mt (k.mem u).mpr hw),hh.2]

theorem rim_window (k : Data θ d r) {u : ℝ} (hu : sin u = 0) :
    Window d ((circle θ).start r) ((circle θ).finish r) (base θ r) 0
      (Bow.arm (θ,r) d u) := by
  have hg := circle_guide k.base
  have hs := hg.near r k.radius
  have he := hg.far r k.radius
  rw [circle_center,circle_radius] at hs he
  have h₁ : ((circle θ).start r).re = 0 := by
    simp only [circle,line,Complex.smul_re,Bow.Fan.unit,cos_pi_div_two,smul_zero]
  have h₂ : ((circle θ).finish r).re = 0 := by
    simp only [circle,line,Complex.smul_re,Bow.Fan.unit,cos_pi_div_two,smul_zero]
  have hn (x : ℂ) : 0 ≤ 2*d*reach ((circle θ).start r) ((circle θ).finish r) x :=
    mul_nonneg (mul_nonneg two_pos.le k.turn.1.le) (reach_nonneg ..)
  have hp {x : ℂ} := (power_pos (x := x) (by linarith only [(base_range k.base k.radius).1] :
    0 < base θ r) (c := (0:ℂ)))
  rw [Bow.arm,base_disk k.base k.radius]
  constructor
  · rintro x (hx|hx)
    · rcases near ((circle θ).start r) ((circle θ).finish r) x with h|h
      · rw [← h]
        exact edge_high k hu hs h₁ hx
      rw [← h]
      exact edge_high k hu he h₂ hx
    exact add_pos_of_pos_of_nonneg (hp.mpr hx) (hn x)
  intro x hx
  exact (not_lt.mp (mt hp.mp (fun hh => hx (.inr hh)))).trans (hn x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Hinge
end
