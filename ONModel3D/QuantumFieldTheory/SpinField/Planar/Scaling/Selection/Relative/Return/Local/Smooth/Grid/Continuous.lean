module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Grid.Local
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Lipschitz

/-! A uniform limit of the next normalized differences bounds the
length cost of every coordinate path on the finer grids. This gives
local Lipschitz continuity of each limiting difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid

open Filter Finset Metric Set
open scoped Topology

variable {I E : Type} [DecidableEq I] [Fintype I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [DecidableEq I] in
private theorem snap_mem_double_ball {b : ℕ} (hb : 0 < b) {k : ℕ}
    {c y : I → ℝ} {R : ℝ} (hy : y ∈ closedBall c R) (hk : mesh b k ≤ R) :
    point b k (snap b k y) ∈ closedBall c (2*R) := by
  refine mem_closedBall.mpr ((dist_triangle _ y c).trans ?_)
  rw [two_mul]
  exact add_le_add ((point_snap_dist hb k y).trans hk) (mem_closedBall.mp hy)

private theorem next_difference_bounded {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)}
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) (w : List I)
    {c : I → ℝ} {R : ℝ} (hR : 0 < R) (hK : closedBall c (2*R) ⊆ U) :
    ∃ D ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ i z, point b k z ∈ closedBall c R →
      ‖normalized b k (F k) (i :: w) z‖ ≤ D := by
  let K := closedBall c (2*R)
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have he : ∀ᶠ k : ℕ in atTop, ∀ i y, y ∈ closedBall c R →
      dist (limit b F (i :: w) y) (sample b F (i :: w) k y) < 1 := by
    have h (i : I) := Metric.tendstoUniformlyOn_iff.mp (sample_uniform hb hF (i :: w) hR hK) 1 zero_lt_one
    exact ((eventually_all_finset univ).mpr (fun i _ => h i)).mono fun k hk i y hy =>
      hk i (mem_univ _) y hy
  choose N C hC hB using fun i : I => (hF K (isCompact_closedBall c (2*R)) hK).1 (i :: w)
  have hB' := (eventually_all_finset (univ : Finset I)).mpr (fun i _ => hB i)
  have hm := ((tendsto_mesh hb).eventually_lt_const hR).mono fun _ h => h.le
  obtain ⟨k,hk⟩ := (he.and (hB'.and hm)).exists
  let B := 1+∑ i, C i*(k+1:ℝ)^(N i)
  have hB₀ : 0 ≤ B := add_nonneg zero_le_one (sum_nonneg fun i _ =>
    mul_nonneg (hC i) (by positivity))
  have hlimit (i : I) (y : I → ℝ) (hy : y ∈ closedBall c R) :
      ‖limit b F (i :: w) y‖ ≤ B := by
    have hs : ‖sample b F (i :: w) k y‖ ≤ C i*(k+1:ℝ)^(N i) :=
      normalized_bound hb₀ _ _ _ _ (hk.2.1 i (mem_univ i) _ (snap_mem_double_ball hb₀ hy hk.2.2))
    have hr : ‖limit b F (i :: w) y-sample b F (i :: w) k y‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (hk.1 i y hy).le
    refine (norm_le_norm_sub_add ..).trans (add_le_add hr (hs.trans ?_))
    exact single_le_sum (f := fun j => C j*(k+1:ℝ)^(N j))
      (fun j _ => mul_nonneg (hC j) (by positivity)) (mem_univ i)
  refine ⟨B+1,add_nonneg hB₀ zero_le_one,he.mono fun k hk i z hz => ?_⟩
  let y := point b k z
  have hclose : ‖sample b F (i :: w) k y-limit b F (i :: w) y‖ ≤ 1 := by
    rw [← dist_eq_norm,dist_comm]
    exact (hk i y hz).le
  have hnorm := (norm_le_norm_sub_add (sample b F (i :: w) k y) (limit b F (i :: w) y)).trans
    (add_le_add hclose (hlimit i y hz))
  dsimp only [y] at hnorm
  rw [sample,snap_point hb₀,add_comm 1] at hnorm
  exact hnorm

theorem limit_lipschitz_on_ball {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)}
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) (w : List I)
    {c : I → ℝ} {R : ℝ} (hR : 0 < R) (hK : closedBall c (2*R) ⊆ U) :
    ∃ D ≥ (0:ℝ), ∀ x ∈ closedBall c (R/2), ∀ y ∈ closedBall c (R/2),
      dist (limit b F w y) (limit b F w x) ≤ D*dist y x := by
  obtain ⟨D,hD,h⟩ := next_difference_bounded hb hF w hR hK
  refine ⟨D*(Fintype.card I:ℝ),mul_nonneg hD (Nat.cast_nonneg _),?_⟩
  intro x hx y hy
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hm := ((tendsto_mesh hb).eventually_lt_const (half_pos hR)).mono fun _ h => h.le
  have happrox : ∀ᶠ k in atTop, dist (sample b F w k y) (sample b F w k x) ≤
      (D*(Fintype.card I:ℝ))*dist (point b k (snap b k y)) (point b k (snap b k x)) := by
    filter_upwards [h,hm] with k hk hm
    have heq : 2*(R/2)=R := by ring
    have hx' : point b k (snap b k x) ∈ closedBall c R := by
      rw [← heq]
      exact snap_mem_double_ball hb₀ hx hm
    have hy' : point b k (snap b k y) ∈ closedBall c R := by
      rw [← heq]
      exact snap_mem_double_ball hb₀ hy hm
    rw [dist_eq_norm,point_dist hb₀,sample,sample]
    exact (bounded_difference_on_ball hb₀ (F k) w hR.le hD hk hx' hy').trans_eq (by ring)
  have ht := (sample_uniform hb hF w hR hK)
  have ht' (a : I → ℝ) (ha : a ∈ closedBall c (R/2)) :
      Tendsto (fun k => sample b F w k a) atTop (𝓝 (limit b F w a)) :=
    ht.tendsto_at (closedBall_subset_closedBall (by linarith only [hR]) ha)
  exact le_of_tendsto_of_tendsto ((ht' y hy).dist (ht' x hx))
    (((point_snap_tendsto hb y).dist (point_snap_tendsto hb x)).const_mul _) happrox

theorem limit_continuousOn {b : ℕ} (hb : 1 < b) {U : Set (I → ℝ)} (hU : IsOpen U)
    {F : ℕ → (I → ℤ) → E} (hF : Estimates b U F) (w : List I) :
    ContinuousOn (limit b F w) U := by
  intro c hc
  obtain ⟨R,hR,hRU⟩ := Metric.isOpen_iff.mp hU c hc
  have hsub : closedBall c (2*(R/3)) ⊆ U := fun x hx =>
    hRU (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith only [hR])))
  obtain ⟨D,hD,h⟩ := limit_lipschitz_on_ball hb hF w (by positivity) hsub
  have hLip : LipschitzOnWith ⟨D,hD⟩ (limit b F w) (closedBall c ((R/3)/2)) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => h y hy x hx
  exact ((hLip.continuousOn c (mem_closedBall_self (by positivity))).continuousAt
    (closedBall_mem_nhds c (by positivity))).continuousWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth.Grid
end
