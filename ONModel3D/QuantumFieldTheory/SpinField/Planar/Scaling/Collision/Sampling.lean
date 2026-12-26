module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Oscillation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import Mathlib.MeasureTheory.Integral.Prod

/-! At distinct centers, the oscillation estimate lets any sufficiently
narrow, positive pair of unit bumps read a point sample. The sampled
masses tend to one before the supports are shrunk. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt
  isUnitBumpAt_unitBumpTest)
open scoped Topology

/-- A positive average stays within the oscillation on the two supports. -/
theorem average_bound {F G : Point 2 → ℝ} {K : Point 2 × Point 2 → ℝ}
    (hF : Integrable F) (hG : Integrable G)
    (hf : ∀ x, 0 ≤ F x) (hg : ∀ y, 0 ≤ G y)
    (hK : Integrable (fun u => K u * F u.1 * G u.2)) {c ε : ℝ}
    (hosc : ∀ x y, F x ≠ 0 → G y ≠ 0 → |K (x, y) - c| ≤ ε)
    (hm : 0 < (∫ x, F x) * ∫ y, G y) :
    dist ((∫ u, K u * F u.1 * G u.2) / ((∫ x, F x) * ∫ y, G y)) c ≤ ε := by
  let w (u : Point 2 × Point 2) := F u.1 * G u.2
  have hw : Integrable w := hF.mul_prod hG
  have he : (∫ u, w u) = (∫ x, F x) * ∫ y, G y := integral_prod_mul F G
  have h : |(∫ u, K u * F u.1 * G u.2) - c * (∫ u, w u)| ≤ ε * (∫ u, w u) := by
    rw [← integral_const_mul, ← integral_sub hK (hw.const_mul _),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hw.const_mul ε) (Eventually.of_forall ?_)
    rintro ⟨x, y⟩
    by_cases hx : F x = 0
    · simp [w, hx]
    by_cases hy : G y = 0
    · simp [w, hy]
    have hp := mul_nonneg (hf x) (hg y)
    change ‖K (x, y) * F x * G y - c * (F x * G y)‖ ≤ ε * (F x * G y)
    rw [mul_assoc, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hosc x y hx hy) hp
  rw [he] at h
  rw [Real.dist_eq, ← mul_div_cancel_right₀ c hm.ne', ← sub_div, abs_div, abs_of_pos hm]
  exact (div_le_iff₀ hm).mpr h

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {x y : Point 2}

private theorem cauchy_of_averages {u : Spacing → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ᶠ a in atBot, dist (u a) c < ε) :
    Tendsto u atBot (𝓝 (limUnder atBot u)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  refine ⟨Metric.ball c (ε / 2), hc, fun i hi j hj => ?_⟩
  rw [Metric.mem_ball] at hi hj
  exact (dist_triangle_right i j c).trans_lt ((add_lt_add hi hj).trans_eq (add_halves ε))

private theorem Input.average (h : Input ν S z μ Δ) (hxy : x ≠ y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f g : RealTest), IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
      ∀ᶠ a in atBot, dist (grid ν z a x y) (pair μ f g) < ε := by
  obtain ⟨δ, hδ, ho⟩ := h.toRegular.oscillation x y hxy (half_pos hε)
  refine ⟨δ, hδ, fun f g hf hg => ?_⟩
  have hm : Tendsto (fun a => gridMass a f * gridMass a g) atBot (𝓝 (1 : ℝ)) := by
    simpa only [hf.mass, hg.mass, mul_one] using
      (Collision.tendsto_gridMass f).mul (Collision.tendsto_gridMass g)
  let A (a : Spacing) := pair (law ν S z a) f g / (gridMass a f * gridMass a g)
  have hA : Tendsto A atBot (𝓝 (pair μ f g)) := by
    simpa only [div_one] using! (h.tendsto_pair f g).div hm one_ne_zero
  filter_upwards [ho, tendsto_spacing_zero.eventually_le_const hδ,
    tendsto_spacing_zero.eventually_le_const zero_lt_one,
    hm.eventually_const_lt zero_lt_one, Metric.tendsto_nhds.mp hA _ (half_pos hε)]
    with a ha had ha1 hpos hnear
  have hav : dist (A a) (grid ν z a x y) ≤ ε / 2 := by
    unfold A
    rw [pair_grid h.free h.raw z f g a ha1,
      ← integral_rounded f ha1, ← integral_rounded g ha1]
    refine average_bound (K := fun u => grid ν z a u.1 u.2)
      (integrable_rounded f ha1) (integrable_rounded g ha1)
      (fun _ => hf.nonneg _) (fun _ => hg.nonneg _)
      (integrable_pair_grid ν z f g a ha1) ?_ ?_
    · intro u v hu hv
      exact ha (cell a u) (cell a v) (cell a x) (cell a y)
        (Metric.mem_closedBall.mp (hf.support hu)) (Metric.mem_closedBall.mp (hg.support hv))
        ((rounded_dist a x).trans had) ((rounded_dist a y).trans had)
    · rwa [integral_rounded f ha1, integral_rounded g ha1]
  rw [dist_comm] at hav
  exact (dist_triangle _ (A a) _).trans_lt ((add_lt_add_of_le_of_lt hav hnear).trans_eq
    (add_halves ε))

/-- The same off-diagonal kernel is obtained from arbitrary moving sites
and from arbitrary shrinking continuum test profiles. -/
theorem Input.sampling (h : Input ν S z μ Δ) :
    ∃ K : Point 2 → Point 2 → ℝ, GridLimit ν z K ∧ PairLimit μ K := by
  let K (x y : Point 2) := limUnder atBot (fun a => grid ν z a x y)
  have ht (x y : Point 2) (hxy : x ≠ y) : Tendsto (fun a => grid ν z a x y) atBot (𝓝 (K x y)) := by
    refine cauchy_of_averages (fun ε hε => ?_)
    obtain ⟨δ, hδ, hb⟩ := h.average hxy hε
    exact ⟨_, hb _ _ (isUnitBumpAt_unitBumpTest x δ hδ) (isUnitBumpAt_unitBumpTest y δ hδ)⟩
  refine ⟨K, ?_, ?_⟩
  · intro x y hxy a ha u v hu hv
    have hmesh := Ratio.tendsto_atBot_of_vanishing ha
    refine ((ht x y hxy).comp hmesh).congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    obtain ⟨δ, hδ, ho⟩ := h.toRegular.oscillation x y hxy (half_pos hε)
    filter_upwards [hmesh.eventually ho, ha.eventually_le_const hδ,
      Metric.tendsto_nhds.mp hu _ hδ, Metric.tendsto_nhds.mp hv _ hδ]
      with j hj hδj huj hvj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
    exact (hj (cell (a j) x) (cell (a j) y) (u j) (v j)
      ((rounded_dist (a j) x).trans hδj) ((rounded_dist (a j) y).trans hδj)
      huj.le hvj.le).trans_lt (half_lt_self hε)
  · intro x y hxy f g r hr hf hg
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hb⟩ := h.average hxy (half_pos hε)
    filter_upwards [hr.eventually_le_const hδ] with j hj
    rw [dist_comm]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    exact le_of_tendsto ((ht x y hxy).dist tendsto_const_nhds)
      ((hb _ _ ((hf j).mono hj) ((hg j).mono hj)).mono fun _ he => he.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
