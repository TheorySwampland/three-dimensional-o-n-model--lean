module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The normalized developed coordinate separates the two clipped lobes quantitatively. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Metric Set Corner.Thin Bow.Fan

variable {c p q x y : ℂ} {X Y : Set ℂ} {ρ C h : ℝ}

open Bow.Fan (direction)

private theorem developed_gap {a b : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hn : p ≠ q) (hh : 0 < h) (hC : 0 ≤ C*h) (hs : C*h ≤ 1/16)
    (ha : a ∈ first p q C 1 h) (hb : b ∈ second p q C h)
    (hd : 1*h ≤ dist p b) : h^3/16 ≤ dist a b := by
  have h₁ := ha.2.1.trans (min_le_left ..)
  rw [one_mul] at h₁ hd
  have ha₀ := (dist_pos.mp (hh.trans_le h₁)).symm
  have hb₀ := (dist_pos.mp (hh.trans_le hd)).symm
  have hu := (wing_first hp hq hn hC hs one_pos hh ha).1
  have hv := (wing_second hp hq hn hC hs hb hb₀).1
  have he := Complex.re_le_norm (develop p q a - develop p q b)
  rw [Complex.sub_re,← dist_eq_norm,develop_distance hp q ha₀ hb₀] at he
  have hm : dist p q ≤ 2 := by
    simpa only [dist_zero_left,dist_zero_right,hp,hq,one_add_one_eq_two] using dist_triangle p 0 q
  have hq' := he.trans (mul_le_mul_of_nonneg_right hm
    (div_nonneg dist_nonneg (mul_nonneg dist_nonneg dist_nonneg)))
  have hl : h/16 ≤ dist a b / (dist p a * dist p b) := by linarith only [hu,hv,hq']
  have hx := (le_div_iff₀ (mul_pos (hh.trans_le h₁) (hh.trans_le hd))).mp hl
  have hy := mul_le_mul_of_nonneg_left (mul_le_mul h₁ hd hh.le dist_nonneg)
    (by positivity : 0 ≤ h/16)
  linarith only [hx,hy]

local notation "L" => lobe c p q ρ C h
variable (d : Rim C h c p q ρ X Y) (hh : 0 < h)

include d hh in
theorem point_first (hx : x ∈ L ∩ side c p q) :
    point c ρ x ∈ first (point c ρ p) (point c ρ q) C 1 h := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) d.size.1
  have he := point_lobe hρ d.size.2 hh hx.1
  exact ⟨he.1,he.2,(point_side hρ d.start d.finish).mpr hx.2⟩

include d hh in
theorem point_second (hx : x ∈ L \ side c p q) :
    point c ρ x ∈ second (point c ρ p) (point c ρ q) C h ∧
    1*h ≤ dist (point c ρ p) (point c ρ x) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) d.size.1
  have he := point_lobe hρ d.size.2 hh hx.1
  exact ⟨⟨he.1,mt (point_side hρ d.start d.finish).mp hx.2⟩,he.2.trans (min_le_left ..)⟩

include d hh in
theorem gap {a b : ℝ} (ha : h ≤ a) (hb : h ≤ b)
    (hX : IsOpen X) (hY : IsOpen Y) (hC : 0 ≤ C*h) (hs : C*h ≤ 1/16) :
    Cell.gap (clip (ball c ρ) p q a b X) (clip (ball c ρ) p q a b Y) (ρ*(h^3/32)) := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) d.size.1
  have ht := trimmed ha hb d hX hY
  intro x hx y hy
  have hu := point_first d hh (ht.change ⟨hx.1,fun h => hx.2 (subset_closure h.2)⟩)
  have hv := point_second d hh (ht.probe hy)
  have he := developed_gap (point_end hρ d.start).1 (point_end hρ d.finish).1
    (point_ne hρ d.proper) hh hC hs hu hv.1 hv.2
  rw [point_dist hρ] at he
  rw [← lt_inv_mul_iff₀ hρ]
  exact lt_of_lt_of_le (by linarith only [show 0 < h^3 by positivity]) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
