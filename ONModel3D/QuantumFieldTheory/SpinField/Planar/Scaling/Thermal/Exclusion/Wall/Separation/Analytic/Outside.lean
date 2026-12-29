module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Coordinates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Aperture

/-! A stationary exterior reading need only avoid two fixed
neighborhoods, one around the motion and one around the second point.
The test may depend on an infinite set of lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology

variable {ι : Type*} {m : ℕ} {l : Filter ι} {N : ι → ℕ}
    {S : Finset (Point 2)} {e : Fin m ≃ ↥S} {o v : Point 2} {r t : ℝ}
    {W : ι → Stress.Fixed.Observable} {x : ι → Fin (m+2) → Site}

def Away (l : Filter ι) (N : ι → ℕ) (W : ι → Stress.Fixed.Observable) (o v : Point 2) (r : ℝ) : Prop :=
  ∀ᶠ i in l, DependsOn (W i) {u | 100*r ≤ dist (scale (N i) u) o ∧
    100*r ≤ dist (scale (N i) u) v}

theorem Away.exterior (h : Away l N W o v r) (hn : Tendsto N l atTop)
    (hr : 0 < r) (ht : |t| ≤ r) (hs : ∀ y ∈ S, y ∈ shell)
    (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k)) l (𝓝 (location e o v r t k))) :
    ∀ᶠ i in l, Exterior (W i) (x i) (fun k => ⌊aperture e r k*N i⌋₊) := by
  have ha (k) : dist (location e o v r t k) o ≤ 76*r ∨ location e o v r t k = v := by
    cases k using Fin.cases with
    | zero => exact Or.inl (near_origin hr ht o (y := 0) (by simp))
    | succ k =>
      cases k using Fin.cases with
      | zero => exact Or.inr rfl
      | succ k => exact Or.inl (near_origin hr ht o (hs _ (e k).property).2.le)
  filter_upwards [h,hn.eventually (eventually_gt_atTop 0),
    eventually_all.mpr fun k => (hx k).eventually (Metric.ball_mem_nhds _ hr)] with i hi hi' hu k
  apply hi.mono
  intro u hgap hh
  have he := Critical.mem_box_norm.mp (Critical.Cut.box_subset (Nat.sub_le _ 1) hh)
  rw [← dist_eq_norm] at he
  obtain ⟨hp,hk⟩ := aperture_bound hr e k
  have hd : dist (scale (N i) u) (scale (N i) (x i k)) ≤ r/100 := by
    refine (scale_dist ..).trans ((div_le_iff₀ (Nat.cast_pos.mpr hi')).mpr ?_)
    exact he.trans ((Nat.floor_le (mul_nonneg hp.le (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)))
  have hv := (dist_triangle (scale (N i) u) (scale (N i) (x i k))
    (location e o v r t k)).trans_lt (add_lt_add_of_le_of_lt hd (Metric.mem_ball.mp (hu k)))
  rcases ha k with h₁|h₁
  · linarith only [hr,hgap.1,hv,h₁,dist_triangle (scale (N i) u) (location e o v r t k) o]
  rw [h₁] at hv
  linarith only [hr,hgap.2,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
