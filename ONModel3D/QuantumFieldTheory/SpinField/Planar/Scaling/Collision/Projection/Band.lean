module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! The remote block and the probe sites lie inside the enlarged band.
Each fitted layer misses the entire band, leaving a margin of one
window radius even when the probe cutoff tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le mesh_limit smooth_spot spot)
open Collision.Evolution (FitsAt Fits BudgetAt Budget)
open Collision.Ring (Stack)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)
open Pole (remote)

theorem sites_region (W : Peak.Windows) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ probeSites W n, point n i ∈ W.second.region :=
  W.second.in_region W.pos

theorem probe_clear (W : Peak.Windows) {R δ : ℝ} (hr : 10 ≤ R) (hδ : 0 < δ) :
    ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs}, Sites W a.2 δ P N →
      ∀ L : Legs, (∀ i ∈ L, i.2 ∈ (spot (remote R) a).support) →
      Coupled.Clear (band W R hδ) a.2 P (N ++ L) := by
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually (sites_region W),
    ((smooth_spot (remote R)).mono cluster_le).located _ W.pos] with a hw hl P N h L hL
  have inside (i : Site) (hi : i ∈ probeSites W a.2) :
      point a.2 i ∈ (band W R hδ).set := by
    have hd : dist (point a.2 i) W.g ≤ 2*W.r := hw i hi
    exact Or.inl (Metric.mem_closedBall.mpr (by linarith only [hd,W.pos]))
  refine ⟨fun i hi => inside _ (h.pos i hi), ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · exact inside _ (h.neg j hj)
    exact Or.inr (Metric.mem_closedBall.mpr
      (by linarith only [hl j.2 (hL j hj), W.pos]))
  · intro i hi j hj he
    change min W.r δ / 4 ≤ dist (point a.2 i.2) (point a.2 j.2)
    rcases List.mem_append.mp hj with hj | hj
    · linarith only [h.sep i hi j hj he, min_le_right W.r δ, hδ]
    have hn := (W.safe _ (Or.inr (hw _ (h.pos i hi)))).2.2
    have ht := dist_triangle4 0 (point a.2 i.2) (point a.2 j.2) (remote R)
    rw [dist_zero_left, dist_zero_left] at ht
    linarith only [ht, Pole.le_remote R, hr, W.small, hn, hl j.2 (hL j hj), min_le_left W.r δ]

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {R δ : ℝ} {Q : BudgetAt ν z Γ}
    {W : Peak.Windows} {hδ : 0 < δ} {S : Stack}

private theorem outside (hf : FitsAt Q (band W R hδ) S) (j : Fin S.length)
    {y : Point 2} (hy : y ∈ (S.zone j).region) : y ∉ region W R := by
  intro hm
  have hd := (hf.safe j).away y hm y hy
  exact (half_pos (band W R hδ).pos).not_ge (hd.trans_eq (dist_self _))

theorem probe_away_at (hf : FitsAt Q (band W R hδ) S) {x : Point 2} (hx : x ∈ W.second.region)
    (j : Fin S.length) {y : Point 2} (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y := by
  change dist x W.g ≤ 2*W.r at hx
  by_contra! hd
  exact outside hf j hy (Or.inl (Metric.mem_closedBall.mpr
    (by linarith only [hx,hd,dist_triangle_left y W.g x])))

theorem remote_away_at (hf : FitsAt Q (band W R hδ) S) {x : Point 2}
    (hx : dist x (remote R) ≤ W.r) (j : Fin S.length) {y : Point 2}
    (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y := by
  by_contra! hd
  exact outside hf j hy (Or.inr (Metric.mem_closedBall.mpr
    (by linarith only [hx,hd,dist_triangle_left y (remote R) x])))

end

variable {ν : State} {z : UnitFn} {Δ R δ : ℝ} {Q : Budget ν z Δ}
    {W : Peak.Windows} {hδ : 0 < δ} {S : Stack}

theorem probe_away (hf : Fits Q (band W R hδ) S) {x : Point 2} (hx : x ∈ W.second.region)
    (j : Fin S.length) {y : Point 2} (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y :=
  probe_away_at hf.general hx j hy

theorem remote_away (hf : Fits Q (band W R hδ) S) {x : Point 2}
    (hx : dist x (remote R) ≤ W.r) (j : Fin S.length) {y : Point 2}
    (hy : y ∈ (S.zone j).region) : W.r ≤ dist x y :=
  remote_away_at hf.general hx j hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection
