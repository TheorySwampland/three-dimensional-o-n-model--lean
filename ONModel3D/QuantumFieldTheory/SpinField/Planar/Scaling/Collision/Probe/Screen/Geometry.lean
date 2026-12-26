module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room.Geometry

/-! Distances to the remote block grow linearly with the remote
radius. The cost at a probe instead uses the fixed window radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open QFTInfra.Foundation
open NonGaussian.Harmonic.Spatial (point)
open Pole (remote)
open Replica.Free (Legs)
open Vertical (center)

variable {W : Peak.Windows} {R c : ℝ} {n k : ℕ} {P N : Legs} {x y : Point 2} {i : Site}

theorem remote_gap (hr : 10 ≤ R) (hx : ‖x‖ ≤ 2) (hy : dist y (remote R) ≤ W.r) :
    R/4 ≤ dist x y := by
  have ht := dist_triangle4 0 x y (remote R)
  rw [dist_zero_left, dist_zero_left] at ht
  linarith only [ht, Pole.le_remote R, hr, W.small, hx, hy]

theorem center_small (hc : c ≤ W.r) {e : Bool} (hx : dist x (center e) ≤ c) : ‖x‖ ≤ 2 := by
  have ht := dist_triangle 0 (center e) x
  rw [dist_zero_left, dist_zero_left, dist_comm (center e)] at ht
  have hn : ‖center e‖ ≤ 1 := by cases e <;> simp [center, Pole.tip_norm]
  linarith only [ht, hn, hx, hc, W.small]

theorem center_gap (hc : c ≤ W.r) {e : Bool} (hx : dist x (center e) ≤ c)
    (hy : y ∈ W.first.region ∪ W.second.region) : W.r/4 ≤ dist x y := by
  have hb := W.safe y hy
  refine le_trans ?_ (Evolution.le_dist_of_near hx ⟨hb.1,hb.2.1⟩)
  linarith only [hc, W.pos]

theorem toll_far (hi : dist (point n i) (remote R) ≤ W.r) : toll W R n i = R :=
  ite_eq_left hi

theorem Ends.toll_far (he : Ends W R c n k P N) (l : Bool × Site) (hl : l ∈ N) :
    toll W R n l.2 = R :=
  Probe.toll_far (he.neg l hl)

theorem toll_probe (hr : 10 ≤ R) (hi : point n i ∈ W.second.region) : toll W R n i = W.r := by
  refine ite_eq_right fun h => ?_
  have hd := remote_gap hr (W.safe _ (Or.inr hi)).2.2 h
  rw [dist_self] at hd
  linarith only [hr, hd]

theorem toll_range (W : Peak.Windows) (R : ℝ) (n : ℕ) :
    Ring.Range {W.r, R} (toll W R n) := by
  intro i
  unfold toll
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
