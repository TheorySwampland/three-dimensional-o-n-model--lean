module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Shell
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball

/-! A separator between the insertion and the quarter-radius lattice
wall. Enlarging the covering cubes still leaves a compact physical
annulus strictly outside the prescribed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics Critical Critical.Interaction
open QFTInfra.Foundation (Point)
open NonGaussian.Height (point)
open Current.Twist.Row.Surface (point_step site_bound)
open Recovery (location)
open Recovery.Block

def wall (D : Finset Site) := neighborhood D \ D

def inner (n : ℕ) := ball ((n:ℝ)/8)

def outer (n : ℕ) := wall (ball (width 1 n))

def middle (r : ℝ) := (r + 1/4) / 2

def clearance (r : ℝ) := (1/4 - r) / 4

def zone (r : ℝ) := {x : Point 2 | r + clearance r ≤ radius x ∧ radius x ≤ 1}

variable {r : ℝ} {n k L : ℕ} {x y : Site}

theorem zone_compact (r : ℝ) : IsCompact (zone r) := by
  have hc : IsClosed (zone r) := (isClosed_le continuous_const Collision.radius_continuous).inter
    (isClosed_le Collision.radius_continuous continuous_const)
  refine (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset hc fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Collision.norm_le_radius x).trans hx.2

theorem zone_subset (hr : r < 1/4) : zone r ⊆ {x : Point 2 | r < radius x} :=
  fun _ hx => (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hr) (by norm_num))).trans_le hx.1

theorem norm_wall {t : ℝ} (h : x ∈ wall (ball t)) : t ≤ ‖point x‖ ∧ ‖point x‖ < t + 2 := by
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp h
  obtain ⟨y,hy,hd⟩ := Recovery.Block.Compact.Cut.near hx
  rw [dist_eq_norm] at hd
  refine ⟨le_of_not_gt fun lt => hn (mem_ball.mpr lt), ?_⟩
  have hu := norm_sub_le_norm_sub_add_norm_sub (point x) (point y) 0
  rw [sub_zero, sub_zero] at hu
  linarith only [hd,hu,point_step x y,mem_ball.mp hy]

theorem zone_patch (hn : 0 < n) (hl : 1/8 < r) (hr : r < 1/4)
    (hk : 1 ≤ k) (hc : 6*(k:ℝ) ≤ clearance r * n)
    (hx : x ∈ wall (ball (middle r * n))) (hy : y ∈ move x (box (3*k))) :
    location (reciprocal n hn) y ∈ zone r ∧ y ∉ inner n := by
  obtain ⟨hu,hv⟩ := norm_wall hx
  have hd := Stiffness.Walk.mem_ball.mp hy
  rw [dist_eq_norm] at hd
  push_cast at hd
  have hm := abs_norm_sub_norm_le (point y) (point x)
  have he := abs_le.mp (hm.trans (point_step y x))
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ := mul_lt_mul_of_pos_right hl hn'
  have h₂ := mul_lt_mul_of_pos_right hr hn'
  unfold clearance at hc
  unfold middle at hu hv
  have ha : (r + clearance r) * n ≤ ‖point y‖ := by
    unfold clearance
    linarith only [hu,he.1,hd,hc]
  have hb : ‖point y‖ ≤ (n:ℝ) := by
    linarith only [hv,he.2,hd,hc,hk',h₁,hn']
  constructor
  · change r + clearance r ≤ radius (fun i => (reciprocal n hn).val * (y i : ℝ)) ∧
      radius (fun i => (reciprocal n hn).val * (y i : ℝ)) ≤ 1
    rw [radius_sample]
    exact ⟨(le_div_iff₀ hn').mpr ha, (div_le_one hn').mpr hb⟩
  intro h
  unfold clearance at ha
  linarith only [ha,h₁,h₂,mem_ball.mp h]

theorem middle_bound (hr : r < 1/4) (hn : 0 < n) :
    wall (ball (middle r * n)) ⊆ move 0 (box ((1+2)*n)) := by
  intro x hx
  refine Stiffness.Walk.mem_ball.mpr ?_
  rw [dist_zero_right]
  refine (site_bound (norm_nonneg (point x))
    (NonGaussian.Height.Wave.abs_coord_le (point x))).trans ?_
  have h := (norm_wall hx).2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he := mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn)
  push_cast
  unfold middle at h
  linarith only [h,hn',he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
