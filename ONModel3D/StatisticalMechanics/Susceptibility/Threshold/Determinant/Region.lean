module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
public import ONModel3D.StatisticalMechanics.Translation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Spread
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The insertion is updated inside a wall at radius ⌊R/J⌋. For all
large fixed J, the two magnetic windows stay outside this wall. A single
larger box contains the wall and both windows throughout the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid

open PhaseDiagram Direction Filter
open Decay.Tensor (point corner norm_corner_le)
open Decay.Chain (corner_add site_norm)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open QuantumFieldTheory.SpinField.Critical.Activation (neighborhood_box)
open XY.Current.Packing (neighborhood_move_subset)

def interior (R J : ℕ) (y : Point) : Finset Site :=
  move (corner R y) (box (R / J - 1))

variable {J L B R : ℕ} {x y z : Point}

private theorem radius (hJ : 1 ≤ J) (hR : J ≤ R) (hL : J ≤ L) (x : Point)
    (u : Cube (R/L)) : dist (point R (u.val + corner R x)) x ≤ 4 / (J:ℝ) := by
  have hr := hJ.trans hR
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  rw [← corner_add hr]
  refine (dist_triangle _ (x + point R u.val) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left]
  have hr' : (2:ℝ)/R ≤ 2/J :=
    div_le_div_of_nonneg_left zero_le_two hj (Nat.cast_le.mpr hR)
  have hl' : (2:ℝ)/L ≤ 2/J :=
    div_le_div_of_nonneg_left zero_le_two hj (Nat.cast_le.mpr hL)
  refine (add_le_add ((norm_corner_le hr _).trans hr')
    ((displacement hr (hJ.trans hL) u).trans hl')).trans_eq ?_
  ring

private theorem inside (hB : ‖x‖ + 4 ≤ B) (hR : 1 ≤ R) (hL : 1 ≤ L) (u : Cube (R/L)) :
    u.val + corner R x ∈ box (B*R) := by
  have h := radius le_rfl hR hL x u
  rw [dist_eq_norm, Nat.cast_one, div_one] at h
  rw [mem_box_norm, Nat.cast_mul]
  refine site_norm hR ((norm_le_norm_sub_add _ x).trans ?_)
  linarith only [h,hB]

theorem interior_inside (hy : ‖y‖ + 4 ≤ B) (hJ : 1 ≤ J) (hR : J ≤ R) :
    neighborhood (interior R J y) ⊆ box (B*R) := by
  have hj : 1 ≤ R / J := (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hR)
  have he := neighborhood_box (R / J - 1)
  rw [Nat.sub_add_cancel hj] at he
  refine (neighborhood_move_subset _ _).trans
    ((Finset.map_subset_map.mpr he).trans ?_)
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  change corner R y + u ∈ box (B*R)
  rw [add_comm]
  exact inside hy (hJ.trans hR) hJ ⟨u,hu⟩

private theorem apart (hJ : 1 ≤ J) (hR : J ≤ R) (hL : J ≤ L)
    (hx : 8 / (J : ℝ) < dist y x) (u : Cube (R/L)) :
    u.val + corner R x ∉ interior R J y := by
  intro hu
  have hv : u.val + corner R x - corner R y ∈ box (R/J - 1) :=
    (mem_move (corner R y) _).mp (by simpa only [interior, add_sub_cancel] using hu)
  have hq := radius hJ hR le_rfl y ⟨_, (QuantumFieldTheory.SpinField.Critical.Cut.box_subset
    (Nat.sub_le (R/J) 1)) hv⟩
  simp only [sub_add_cancel] at hq
  have h := (dist_triangle y (point R (u.val + corner R x)) x).trans
    (add_le_add ((dist_comm _ _).trans_le hq) (radius hJ hR hL x u))
  exact hx.not_ge (h.trans_eq (by ring))

theorem support_separated (hJ : 1 ≤ J) (hR : J ≤ R) (hL : J ≤ L)
    (hx : 8 / (J : ℝ) < dist y x) (hz : 8 / (J : ℝ) < dist y z)
    (hx' : ‖x‖ + 4 ≤ B) (hz' : ‖z‖ + 4 ≤ B)
    (i : Label (R/L)) :
    support x z R i ∈ box (B*R) ∧ support x z R i ∉ interior R J y := by
  cases i with
  | inl u => exact ⟨inside hx' (hJ.trans hR) (hJ.trans hL) u, apart hJ hR hL hx u⟩
  | inr u => exact ⟨inside hz' (hJ.trans hR) (hJ.trans hL) u, apart hJ hR hL hz u⟩

theorem gap (h : y ≠ x) : ∀ᶠ J : ℕ in atTop, 8 / (J:ℝ) < dist y x := by
  have hp := dist_pos.mpr h
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (8 / dist y x)]
    with J hJ hj
  exact (div_lt_iff₀' (Nat.cast_pos.mpr hJ : (0 : ℝ) < J)).mpr ((div_lt_iff₀ hp).mp hj)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
end
