module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Smooth.Trace

/-!
# Analyticity of a lattice limit from bounded holomorphic charts

A chart centered at the chosen mesh representative of `y` is used
throughout one open neighborhood. The moving offsets converge in complex
coordinates. The uniform variation estimate allows evaluating the charts
at the limiting offsets.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Difference

open Critical Filter Metric QFTInfra.Foundation
open scoped Topology

variable {n : ℕ} {a : ℕ → Spacing} {F : ℕ → (Fin n → Site) → ℝ} {G : Config 2 n → ℝ}
    {y : Config 2 n}

private def toComplex (v : Config 2 n) : ComplexConfig 2 n :=
  fun i d => (v i d : ℂ)

private theorem toComplex_norm (v : Config 2 n) : ‖toComplex v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (complexSlice_norm (v i)).trans (norm_le_pi_norm v i)

private theorem offsetPoint_tendsto {q : ℕ → Fin n → Site} {v : Config 2 n}
    (hq : Tendsto (fun k => position (a k) ∘ q k) atTop (𝓝 v)) :
    Tendsto (fun k => offsetPoint (a k) (q k)) atTop (𝓝 (toComplex v)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have ht := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq i) j)
  simpa only [Function.comp_def, offsetPoint, toComplex, position, Complex.ofReal_mul,
    Complex.ofReal_intCast] using ht

private theorem add_tendsto {x q : ℕ → Fin n → Site} {v : Config 2 n}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y))
    (hq : Tendsto (fun k => position (a k) ∘ q k) atTop (𝓝 v)) :
    Tendsto (fun k => position (a k) ∘ (x k + q k)) atTop (𝓝 (y + v)) := by
  refine (hx.add hq).congr fun k => ?_
  funext i j
  simp [position, mul_add]

private theorem tendsto_chart_at_offset {P : ℕ → ComplexConfig 2 n → ℂ}
    {R M : ℝ} {ε : ℕ → ℝ} (hR : 0 < R) (hd : ∀ k, DifferentiableOn ℂ (P k) (ball 0 R))
    (hb : ∀ k z, z ∈ ball 0 R → ‖P k z‖ ≤ M) (hε : Tendsto ε atTop (𝓝 0))
    {v : Config 2 n} (hv : ‖v‖ ≤ R / 2)
    {w : ℕ → ComplexConfig 2 n} (hw : Tendsto w atTop (𝓝 (toComplex v)))
    {f : ℕ → ℝ} {b : ℝ} (hf : Tendsto f atTop (𝓝 b))
    (he : ∀ k, w k ∈ ball 0 R → ‖(f k : ℂ) - P k (w k)‖ ≤ ε k) :
    Tendsto (fun k => P k (toComplex v)) atTop (𝓝 (b : ℂ)) := by
  have hv' := (toComplex_norm v).trans hv
  have hm : toComplex v ∈ ball 0 R := mem_ball_zero_iff.mpr (hv'.trans_lt (half_lt_self hR))
  have h₁ : Tendsto (fun k => P k (w k)) atTop (𝓝 (b : ℂ)) := by
    apply ((Complex.continuous_ofReal.tendsto b).comp hf).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hε
    filter_upwards [hw.eventually (isOpen_ball.eventually_mem hm)] with k hk
    rw [dist_eq_norm]
    exact he k hk
  apply h₁.congr_dist
  have hl := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul (2 * M / (R / 2))
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [Metric.tendsto_nhds.mp hw _ (half_pos hR)] with k hk
  exact chart_variation (hd k) (hb k) hv' hk

private theorem analyticAt_chart_trace {P : ℕ → ComplexConfig 2 n → ℂ}
    {r R M : ℝ} (hr : 0 < r) (hrR : 8 * r ≤ R) (hM : 0 ≤ M)
    (hd : ∀ k, DifferentiableOn ℂ (P k) (ball 0 R))
    (hb : ∀ k z, z ∈ ball 0 R → ‖P k z‖ ≤ M)
    (ht : ∀ v : Config 2 n, ‖v‖ ≤ r → Tendsto (fun k => P k (toComplex v)) atTop
      (𝓝 (G (y + v) : ℂ))) : AnalyticAt ℝ G y := by
  let E := (LinearEquiv.curry ℝ ℝ (Fin n) (Fin 3)).toContinuousLinearEquiv
  let U := (LinearEquiv.curry ℂ ℂ (Fin n) (Fin 3)).toContinuousLinearEquiv
  have hm : Set.MapsTo U (ball 0 (8 * r)) (ball 0 R) := by
    intro z hz
    have hz' := (mem_ball_zero_iff.mp hz).trans_le hrR
    have hR : 0 < R := (by positivity : 0 < 8 * r).trans_le hrR
    rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
    intro i
    refine (pi_norm_lt_iff hR).mpr fun d => ?_
    exact (norm_le_pi_norm z (i, d)).trans_lt hz'
  have hE (u) (hu : ‖u‖ ≤ r) : ‖E u‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr.le).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hr.le).mpr fun d => ?_
    exact (norm_le_pi_norm u (i, d)).trans hu
  let f := fun u => G (y + E u)
  have ha : AnalyticAt ℝ f 0 := analyticAt_trace (P := fun k => P k ∘ U)
    hr hM (fun k => (hd k).comp U.differentiable.differentiableOn hm)
    (fun k z hz => hb k _ (hm hz)) (fun u hu => ht (E u) (hE u hu))
  let inv := fun w : Config 2 n => E.symm (w - y)
  have hInv : AnalyticAt ℝ inv y :=
    (E.symm.analyticAt _).comp ((analyticAt_id (z := y)).sub analyticAt_const)
  have h0 : inv y = 0 := by simp [inv]
  have he : f ∘ inv = G := by
    funext w
    simp [f, inv]
  rw [← h0] at ha
  exact he ▸ ha.comp hInv

/-- Node values on the mesh determine an analytic limit. It suffices to
have a representative of each physical displacement on the same mesh. -/
theorem HasCharts.analyticAt (h : HasCharts a F)
    (hmesh : ∀ v : Config 2 n, ∃ q : ℕ → Fin n → Site,
      Tendsto (fun k => position (a k) ∘ q k) atTop (𝓝 v))
    (hG : ∀ (x : ℕ → Fin n → Site) (w : Config 2 n), Function.Injective w →
      Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 w) →
      Tendsto (fun k => F k (x k)) atTop (𝓝 (G w)))
    (hy : Function.Injective y) : AnalyticAt ℝ G y := by
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_injective_config n).mem_nhds hy)
  obtain ⟨R, M, ε, hR, hM, hε, he⟩ :=
    h _ (isCompact_closedBall y s) (fun _ hz => hsub hz)
  obtain ⟨x, hx⟩ := hmesh y
  have hcenter : ∀ᶠ k in atTop, HasChart (a k) (F k) (x k) R M (ε k) := by
    filter_upwards [he, hx.eventually (closedBall_mem_nhds y hs)] with k hk hk'
    exact hk _ hk'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hcenter
  choose P hd hb hp using fun k => hN (k + N) (Nat.le_add_left _ _)
  let r := min s (R / 8)
  have hr : 0 < r := lt_min hs (by positivity)
  have hrR : 8 * r ≤ R := by linarith only [show r ≤ R / 8 from min_le_right _ _]
  refine analyticAt_chart_trace hr hrR hM hd hb ?_
  intro v hv
  obtain ⟨q, hq⟩ := hmesh v
  have hyv : Function.Injective (y + v) := by
    apply hsub
    rw [mem_closedBall, dist_self_add_left]
    exact hv.trans (min_le_left _ _)
  have hvR : ‖v‖ ≤ R / 2 := by linarith only [hv, hrR, hR]
  have hε' : Tendsto ε atTop (𝓝 0) := by simpa only [pow_zero, one_mul] using hε 0
  have shift := tendsto_add_atTop_nat N
  exact tendsto_chart_at_offset hR hd hb (hε'.comp shift) hvR
    ((offsetPoint_tendsto hq).comp shift)
    ((hG (fun k => x k + q k) (y + v) hyv (add_tendsto hx hq)).comp shift)
    (fun k => hp k (q (k + N)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Difference
end
