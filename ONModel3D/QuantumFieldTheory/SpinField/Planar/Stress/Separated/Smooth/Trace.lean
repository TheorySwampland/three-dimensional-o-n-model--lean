module

public import Mathlib.Analysis.Complex.Schwarz
public import NonzeroQFT.RegularityAnalytic
public import NonzeroQFT.RegularityHolomorphicLimit

/-!
# Real traces of uniformly bounded holomorphic charts

A local Schwarz bound gives continuity of the real trace. Restrict each
chart to one complex coordinate, take a bounded normal-family limit on
that disk, and use the existing joint analyticity criterion for the traces.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Difference

open Filter Metric Function
open scoped Topology NNReal
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_holomorphic_limit_of_norm_le analyticAt_of_bounded_coordinate_sections)

theorem chart_variation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → ℂ} {r M : ℝ} {x y : E} (hd : DifferentiableOn ℂ P (ball 0 r))
    (hb : ∀ z ∈ ball 0 r, ‖P z‖ ≤ M) (hx : ‖x‖ ≤ r / 2) (hy : dist y x < r / 2) :
    dist (P y) (P x) ≤ 2 * M / (r / 2) * dist y x := by
  have hs : ball x (r / 2) ⊆ ball 0 r :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith only [hx])
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono hs) ?_ (mem_ball.mpr hy)
  intro z hz
  have hx' : x ∈ ball 0 r := hs (mem_ball_self (dist_nonneg.trans_lt hy))
  rw [mem_closedBall, dist_eq_norm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb _ (hs hz)) (hb _ hx'))

variable {ι : Type} [Fintype ι]

def complexSlice (u : ι → ℝ) : ι → ℂ := fun i => (u i : ℂ)

theorem complexSlice_norm (u : ι → ℝ) : ‖complexSlice u‖ ≤ ‖u‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
  intro i
  rw [complexSlice, Complex.norm_real]
  exact norm_le_pi_norm u i

private theorem complexSlice_dist (u v : ι → ℝ) :
    dist (complexSlice u) (complexSlice v) ≤ dist u v := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : complexSlice u - complexSlice v = complexSlice (u - v) :=
    funext fun i => (Complex.ofReal_sub (u i) (v i)).symm
  rw [he]
  exact complexSlice_norm _

variable {r M : ℝ} {P : ℕ → (ι → ℂ) → ℂ} {f : (ι → ℝ) → ℝ}

private theorem trace_continuous (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ k, DifferentiableOn ℂ (P k) (ball 0 (8 * r)))
    (hb : ∀ k z, z ∈ ball 0 (8 * r) → ‖P k z‖ ≤ M)
    (ht : ∀ u, ‖u‖ ≤ r → Tendsto (fun k => P k (complexSlice u)) atTop (𝓝 (f u : ℂ))) :
    ContinuousOn f (closedBall 0 r) := by
  let C : ℝ≥0 := ⟨2 * M / (8 * r / 2), by positivity⟩
  apply (LipschitzOnWith.of_dist_le_mul (K := C) ?_).continuousOn
  intro u hu v hv
  rw [mem_closedBall, dist_zero_right] at hu hv
  have hv' : ‖complexSlice v‖ ≤ 8 * r / 2 :=
    (complexSlice_norm v).trans (by linarith only [hv, hr])
  have hd' : dist (complexSlice u) (complexSlice v) < 8 * r / 2 := by
    refine (complexSlice_dist u v).trans_lt ?_
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans_lt (by linarith only [hu, hv, hr])
  rw [← Complex.isometry_ofReal.dist_eq]
  refine le_of_tendsto' ((ht u hu).dist (ht v hv)) fun k => ?_
  exact (chart_variation (hd k) (hb k) hv' hd').trans
    (mul_le_mul_of_nonneg_left (complexSlice_dist u v) C.property)

/-- The limiting trace is jointly real analytic at the center. -/
theorem analyticAt_trace [DecidableEq ι] (hr : 0 < r) (hM : 0 ≤ M)
    (hd : ∀ k, DifferentiableOn ℂ (P k) (ball 0 (8 * r)))
    (hb : ∀ k z, z ∈ ball 0 (8 * r) → ‖P k z‖ ≤ M)
    (ht : ∀ u, ‖u‖ ≤ r → Tendsto (fun k => P k (complexSlice u)) atTop (𝓝 (f u : ℂ))) :
    AnalyticAt ℝ f 0 := by
  refine analyticAt_of_bounded_coordinate_sections hr hM
    (trace_continuous hr hM hd hb ht) ?_
  intro i u hu
  let v := fun z : ℂ => update (complexSlice u) i z
  have hv : Differentiable ℂ v := by
    apply differentiable_pi.mpr
    intro j
    by_cases hji : j = i
    · subst j
      simp only [v, update_self]
      exact differentiable_id
    simp only [v, update_of_ne hji]
    exact differentiable_const _
  have hm : Set.MapsTo v (ball 0 (2 * r)) (ball 0 (8 * r)) := by
    intro z hz
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity : 0 < 8 * r)]
    intro j
    by_cases hji : j = i
    · subst j
      simp only [v, update_self]
      exact (mem_ball_zero_iff.mp hz).trans (by linarith only [hr])
    simp only [v, update_of_ne hji]
    exact ((norm_le_pi_norm _ j).trans (complexSlice_norm u)).trans_lt
      (by linarith only [hu, hr])
  obtain ⟨H, hH, hB, hlim⟩ := exists_holomorphic_limit_of_norm_le
    (l := (atTop : Filter ℕ)) isOpen_ball hM
    (fun k => (hd k).comp hv.differentiableOn hm) (fun k z hz => hb k _ (hm hz))
  refine ⟨H, hH, hB, fun t ht' => hlim (t : ℂ) ?_ ?_⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    linarith only [ht', hr]
  have he : v t = complexSlice (update u i t) := by
    funext j
    by_cases hji : j = i <;> simp [v, complexSlice, hji]
  have ht'' : ‖update u i t‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun j => ?_
    by_cases hji : j = i
    · subst j
      rw [update_self, Real.norm_eq_abs]
      exact ht'
    rw [update_of_ne hji]
    exact (norm_le_pi_norm u j).trans hu
  simpa only [Function.comp_apply, he] using ht _ ht''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Difference
end
