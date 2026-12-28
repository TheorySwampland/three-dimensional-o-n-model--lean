module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Mean
import Mathlib.Tactic.Linarith

/-! Geometry at the two ends of a ramp. Both endpoints stay
away from every time mark in the middle half of the belt. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open StatisticalMechanics Finset
open NonGaussian.Encounter (cube mem_cube cube_card)
open Ramp (Gap ball)
open Ramp.Budget.Geometry (core belt cell corner cell_iff)

variable {c x y z : Site} {R s w : ℕ} {D J V : Finset Site}

theorem positions (g : Gap c R D) (hx : x ∈ ball c R g.low) (hy : y ∉ ball c R g.high) :
    dist x c ≤ (g.a+g.width/8)*R ∧ (g.b-g.width/8)*R < dist y c :=
  ⟨(in_ball (zero_le_one.trans (g.one.trans g.first.le))).mp hx,
    lt_of_not_ge (mt (in_ball (zero_le_one.trans (g.one.trans
      (g.first.le.trans g.second.le)))).mpr hy)⟩

theorem near_end (g : Gap c R D) (hx : x ∈ ball c R g.low) (hy : y ∉ ball c R g.high)
    (hz : z ∈ core g J w) :
    g.width * R / 8 ≤ dist x z ∧ g.width * R / 8 ≤ dist y z := by
  obtain ⟨hx',hy'⟩ := positions g hx hy
  have hs : z ∈ belt g := (mem_filter.mp hz).1
  have hu : dist z c ≤ (g.b - g.width/4) * R :=
    (in_ball (by unfold Gap.width; linarith only [g.one,g.lt] :
      0 ≤ g.b - g.width/4)).mp (mem_sdiff.mp hs).1
  have hl : (g.a + g.width/4) * R < dist z c :=
    lt_of_not_ge (mt (in_ball (by linarith only [g.one,g.width_pos] :
      0 ≤ g.a + g.width/4)).mpr (mem_sdiff.mp hs).2)
  have hm := dist_triangle z x c
  rw [dist_comm z x] at hm
  constructor
  · linarith only [hm,hx',hl]
  linarith only [dist_triangle y z c,hy',hu]

theorem ends (g : Gap c R D) (hx : x ∈ ball c R g.low) (hy : y ∉ ball c R g.high)
    (hY : y ∈ move c (box (2*R))) :
    y-x ∈ box (4*R) ∧ g.width * R / 8 ≤ dist x y := by
  obtain ⟨hu,hl⟩ := positions g hx hy
  constructor
  · have hx' : dist x c ≤ 2*R :=
      hu.trans (mul_le_mul_of_nonneg_right (g.second.le.trans (g.third.le.trans g.two))
        (by positivity))
    have hy' := in_cube.mp hY
    rw [Critical.mem_box_norm,← dist_eq_norm]
    have h := dist_triangle y c x
    rw [dist_comm c x] at h
    push_cast at hy' ⊢
    linarith only [hx',hy',h]
  have h := dist_triangle y x c
  rw [dist_comm y x] at h
  have h₀ := mul_nonneg g.width_pos.le (Nat.cast_nonneg R : (0:ℝ) ≤ R)
  unfold Gap.width at hu hl h₀ ⊢
  linarith only [hu,hl,h,h₀]

theorem tile_cube (hs : 0 < s) (V : Finset Site) (z : Site) :
    tile V (cell s) z ⊆ cube (corner s z) s :=
  fun _ hx => (cell_iff hs).mp (mem_filter.mp hx).2

theorem tile_card (hs : 0 < s) (V : Finset Site) (z : Site) :
    (tile V (cell s) z).card ≤ s^3 :=
  (card_le_card (tile_cube hs V z)).trans_eq (cube_card ..)

theorem tile_enlarged (hs : 0 < s) (V : Finset Site) (z : Site) :
    tile V (cell s) z ⊆ cube (corner s z) (3*s) := by
  intro x hx
  refine mem_cube.mpr fun i => ?_
  have h := mem_cube.mp (tile_cube hs V z hx) i
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
