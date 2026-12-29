module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Shell
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball

/-! A lattice separator and its enlarged covering cubes stay in a compact subset of a single open annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar

open StatisticalMechanics Critical Critical.Interaction Filter
open QFTInfra.Foundation (Point)
open NonGaussian.Height (point)
open Current.Twist.Row.Surface (point_step)
open Planar.Recovery (location)
open Planar.Recovery.Block
open Stress.Fixed.Construction.Mesh.Root.Block (index_mem)
open Barrier (zone zone_patch zone_subset zone_compact norm_wall clearance middle middle_bound)

variable {r : ℝ} {n k L : ℕ} {x y : Site}

def compact (r : ℝ) := zone r ∩ {x : Point 2 | radius x ≤ 3/8}

theorem compact_set (r : ℝ) : IsCompact (compact r) :=
  (zone_compact r).inter_right (isClosed_le Collision.radius_continuous continuous_const)

theorem inside (hl : 3/16 < r) (hr : r < 1/4) : compact r ⊆ shell (4*r) := by
  intro x hx
  have hh := zone_subset hr hx.1
  have hh' : radius x ≤ 3/8 := hx.2
  change r < radius x at hh
  exact ⟨by linarith only [hh],by linarith only [hl,hh']⟩

theorem upper (hn : 0 < n) (hl : 3/16 < r) (hr : r < 1/4)
    (hk : 1 ≤ k) (hc : 6*(k:ℝ) ≤ clearance r * n)
    (hx : x ∈ Barrier.wall (ball (middle r * n))) (hy : y ∈ move x (box (3*k))) :
    location (reciprocal n hn) y ∈ compact r ∧ y ∉ Barrier.inner n := by
  have hz := zone_patch hn (by linarith only [hl]) hr hk hc hx hy
  refine ⟨⟨hz.1,?_⟩,hz.2⟩
  change radius (fun i => (reciprocal n hn).val * (y i : ℝ)) ≤ 3/8
  rw [radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have hv := (norm_wall hx).2
  have hd := Stiffness.Walk.mem_ball.mp hy
  rw [dist_eq_norm] at hd
  push_cast at hd
  have he := (abs_le.mp ((abs_norm_sub_norm_le (point y) (point x)).trans (point_step y x))).2
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ := mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hn)
  have h₂ := mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn)
  unfold clearance at hc
  unfold middle at hv
  linarith only [hv,he,hd,hc,hk',h₁,h₂]

theorem cover (hn : 0 < n) (hl : 3/16 < r) (hr : r < 1/4)
    (hk : 1 ≤ k) (hc : 6*(k:ℝ) ≤ clearance r * n) (hL : n ≤ L*k) :
    ∃ T : Finset Site, T.card ≤ Cover.count 1 L ∧ Cover.bounded T k ∧
      (∃ D : Finset Site, Screen.Separates T k (Barrier.outer n) (Barrier.inner n) D) ∧
      (Screen.region T (2*k) : Set Site) ⊆ location (reciprocal n hn) ⁻¹' compact r := by
  let D := ball (middle r * n)
  let T := Cover.grid 0 k (Barrier.wall D)
  have hs (y : Site) (hy : y ∈ Screen.region T (2*k)) :
      location (reciprocal n hn) y ∈ compact r ∧ y ∉ Barrier.inner n := by
    obtain ⟨c,hc',he⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact upper hn hl hr hk hc hx (Cover.add (Cover.reverse (index_mem 0 k x)) he (by omega))
  have h₁ : Barrier.inner n ⊆ D := by
    apply ball_mono
    unfold middle
    linarith only [mul_lt_mul_of_pos_right (show 1/8 < r by linarith only [hl]) (Nat.cast_pos.mpr hn)]
  have h₂ : D ⊆ ball (width 1 n) := by
    apply ball_mono
    unfold middle width
    linarith only [mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn)]
  exact ⟨T,Cover.grid_card (middle_bound hr hn) hL,Cover.grid_bounded 0 k (Barrier.wall D),
    ⟨D,Cover.grid_cover 0 k (Barrier.wall D),Finset.disjoint_left.mpr fun y hy => (hs y hy).2,
      Or.inr ⟨h₁,Finset.sdiff_disjoint.symm.mono_left h₂⟩⟩,fun y hy => (hs y hy).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Collar
end
