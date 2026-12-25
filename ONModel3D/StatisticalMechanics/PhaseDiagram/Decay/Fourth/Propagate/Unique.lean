module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Mollify
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Glue

/-! Unique continuation for functionals which kill the Laplacians in a preconnected open
set, the functional form of the unique continuation of harmonic functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

variable {ℓ : (Space → ℝ) →ₗ[ℝ] ℝ}

theorem vanish_segment (hℓ : Controlled ℓ) {x₀ v : Space} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hsr : s ≤ r/2) (hv : ‖v‖ ≤ r/4)
    (hh : ∀ q, Smooth q → tsupport q ⊆ ball x₀ (2*r) → ℓ (Δ q) = 0)
    (hz : ∀ᶠ t in 𝓝 (0:ℝ), ℓ (core s (x₀ + t • v)) = 0) : ℓ (core s (x₀ + v)) = 0 := by
  let χ : ContDiffBump x₀ := ⟨r,3*r/2,hr,by linarith⟩
  obtain ⟨E,aE,hE⟩ := exists_curve χ hv
  obtain ⟨L,hL⟩ := hℓ.lift (‖x₀‖ + 2*r)
  have hχ : tsupport χ ⊆ ball x₀ (2*r) := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by change 3*r/2 < _; linarith)
  have hl (t : ℝ) (ht : t ∈ Set.Ioo (-3/2:ℝ) (3/2)) :
      (s⁻¹)^2 * ℓ (core s (x₀ + t • v)) + s * L (E t) = 0 := by
    have h1 : L (E t) = ℓ (error χ (x₀ + t • v)) := by
      rw [hL (E t) fun y hy => ?_,funext (hE t ht)]
      have hy' : y ∈ tsupport χ := by
        by_contra h
        have h2 : (χ : Space → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp h
        have h3 (i : Fin 3) : slope χ i y = 0 := by
          unfold slope
          rw [h2.fderiv_eq]
          simp
        rw [hE t ht,error,laplacian_support h] at hy
        simp [h3] at hy
      have h2 := mem_ball_iff_norm.mp (hχ hy')
      have := norm_le_norm_add_norm_sub' y x₀
      linarith
    have h2 := cutoff_split (x := x₀ + t • v) χ hs (by
      have : |t| ≤ 3/2 := abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
      rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      have := mul_le_mul this hv (norm_nonneg _) (by norm_num)
      change _ < r
      linarith)
    have h3 := hh (fun y => χ y * newton (s⁻¹ • y - s⁻¹ • (x₀ + t • v)))
      (smooth_mul (newton_smooth.comp ((contDiff_const_smul _).sub contDiff_const))
        ⟨χ.contDiff,χ.hasCompactSupport⟩) (tsupport_mul_subset_left.trans hχ)
    rwa [h2,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← h1] at h3
  have hu : AnalyticOnNhd ℝ (fun t => L (E t)) (Set.Ioo (-3/2) (3/2)) := fun t ht =>
    (L.analyticAt _).comp (aE t ht)
  have h0 : (fun t => L (E t)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hz,Ioo_mem_nhds (show (-3/2:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 3/2 by norm_num)] with t h1 h2
    have := hl t h2
    rw [h1,mul_zero,zero_add] at this
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  have h1 := hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
    (show (0:ℝ) ∈ Set.Ioo (-3/2) (3/2) by norm_num) h0
    (show (1:ℝ) ∈ Set.Ioo (-3/2) (3/2) by norm_num)
  have h2 := hl 1 (by norm_num)
  rw [show L (E 1) = 0 from h1,mul_zero,add_zero,one_smul] at h2
  exact (mul_eq_zero.mp h2).resolve_left (by positivity)

/-- The functional vanishes on the smooth functions supported in a ball. -/
def Null (ℓ : (Space → ℝ) →ₗ[ℝ] ℝ) (x : Space) (r : ℝ) : Prop :=
  ∀ k, Smooth k → tsupport k ⊆ ball x r → ℓ k = 0

theorem Null.enlarge (hℓ : Controlled ℓ) {x₀ : Space} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hh : ∀ q, Smooth q → tsupport q ⊆ ball x₀ (2*r) → ℓ (Δ q) = 0) (hz : Null ℓ x₀ δ) :
    Null ℓ x₀ (r/4) := by
  intro k hk hs
  refine vanish_smooth hℓ hk (δ := min (r/2) (δ/2)) (by positivity) fun s ps s1 x hx => ?_
  have hv := (mem_ball_iff_norm.mp (hs hx)).le
  have h := vanish_segment (x₀ := x₀) (v := x - x₀) hℓ hr ps (s1.trans (min_le_left _ _)) hv hh ?_
  · rwa [add_sub_cancel] at h
  · have ht : Filter.Tendsto (fun t : ℝ => ‖t • (x - x₀)‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => ‖t • (x - x₀)‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hδ))] with t ht
    refine hz _ (core_window ps _) ((core_tsupport ps _).trans (closedBall_subset_ball' ?_))
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith [s1.trans (min_le_right (r/2) (δ/2))]

/-- Unique continuation. -/
theorem unique_continuation (hℓ : Controlled ℓ) {Ω : Set Space} (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hh : ∀ q, Smooth q → tsupport q ⊆ Ω → ℓ (Δ q) = 0)
    {x₀ : Space} {δ : ℝ} (h0 : x₀ ∈ Ω) (hδ : 0 < δ) (hz : Null ℓ x₀ δ) {k : Space → ℝ}
    (hk : Smooth k) (hs : tsupport k ⊆ Ω) : ℓ k = 0 := by
  let V : Set Space := {x | ∃ r > 0, Null ℓ x r}
  have hV : IsOpen V := by
    refine Metric.isOpen_iff.mpr fun x ⟨r,hr,hx⟩ => ⟨r/2,by positivity,fun y hy => ?_⟩
    refine ⟨r/2,by positivity,fun k hk hs => hx k hk (hs.trans (ball_subset_ball' ?_))⟩
    linarith [mem_ball.mp hy]
  have hsub : Ω ⊆ V := by
    refine hc.subset_of_closure_inter_subset hV ⟨x₀,h0,δ,hδ,hz⟩ fun x ⟨hx,hxΩ⟩ => ?_
    obtain ⟨R,hR,hb⟩ := Metric.isOpen_iff.mp ho x hxΩ
    obtain ⟨y,⟨r,hr,hy⟩,hd⟩ := Metric.mem_closure_iff.mp hx (R/32) (by positivity)
    have h1 := Null.enlarge hℓ (r := R/4) (by positivity) hr (fun q hq hs => hh q hq
      (hs.trans ((ball_subset_ball' (by rw [dist_comm]; linarith)).trans hb))) hy
    refine ⟨R/32,by positivity,fun k hk hs => h1 k hk (hs.trans (ball_subset_ball' ?_))⟩
    linarith
  refine glue_one (T := ℓ) (fun I F _ => map_sum ℓ F I) hk fun x hx => ?_
  obtain ⟨r,hr,h⟩ := hsub (hs hx)
  exact ⟨r,hr,fun f hf => h f hf.smooth hf.ball⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
