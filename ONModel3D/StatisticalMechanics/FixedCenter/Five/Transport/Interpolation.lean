module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Volume
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Segment

/-! Jacobian and density bounds at every position on the closed transport segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set Matrix Linear

variable {ι : Type*} [Fintype ι] {a d : ι → ℝ} {c : ℝ → ℝ} {s : ℝ}
  {p q : (ι → ℝ) → ℝ} {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

omit [Fintype ι] in
theorem point_mem {z : P} (hz : z ∈ Icc a d ×ˢ Icc a d) (hs : s ∈ Icc 0 1) :
    point s z ∈ Icc a d :=
  (convex_Icc (𝕜 := ℝ) a d) hz.1 hz.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

theorem IsPlan.ae_point_mem (hπ : IsPlan μ ν π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) (hs : s ∈ Icc 0 1) :
    ∀ᵐ w ∂π.map (point s), w ∈ Icc a d := by
  apply (ae_map_iff (continuous_point s).measurable.aemeasurable measurableSet_Icc).mpr
  exact (hπ.ae_prod (hp.ae_mem measurableSet_Icc) (hq.ae_mem measurableSet_Icc)).mono
    fun _ hz => point_mem hz hs

variable [DecidableEq ι] [IsProbabilityMeasure μ]

theorem Regular.segment (hr : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) (hc : Smooth c)
    (ho : IsOptimal μ ν (cost c) π) (hs : s ∈ Icc 0 1) :
    π.map (point s) ≪ volume ∧
    ∀ᵐ z ∂π, p z.1 = (mix (jac (Transport.target π) z.1) s).det *
      volumeDensity (π.map (point s)) (point s z) := by
  have hπ := ho.toIsPlan
  obtain ⟨φ, ψ, hdual⟩ := exists_dual isCompact_Icc (hp.ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) (hc.lipschitzOnWith_cost isCompact_Icc) ho
  obtain ⟨S, hS, _, ha, hg, hd, hpd⟩ := hr.domain hπ hp hq hdual
  let T := Transport.target π
  let W (x : E) := point s (x, T x)
  let M (x : E) := mix (jac T x) s
  have hm : Measurable W :=
    (continuous_point s).measurable.comp (measurable_id.prodMk hr.target.measurable)
  have hmap : μ.map W = π.map (point s) := by
    have h := congrArg (Measure.map (point s)) (hr.map_target hπ)
    erw [Measure.map_map (continuous_point s).measurable
      (measurable_id.prodMk hr.target.measurable)] at h
    exact h
  have hi : InjOn W S := fun x hx y hy e =>
    congrArg Prod.fst (hdual.injOn_point hc hs (hg x hx) (hg y hy) e)
  have hD (x : E) (hx : x ∈ S) : HasFDerivWithinAt W (linear (M x)) S x :=
    (hasFDerivAt_segment (hd x hx) s).hasFDerivWithinAt
  have hdet (x : E) (hx : x ∈ S) : 0 < (linear (M x)).det := by
    rw [det_linear]
    exact mix_det_pos (fun _ => hc.pos _) (hpd x hx) hs
  have hn := fun x hx => (hdet x hx).ne'
  have hac := map_ac_of_det_ne_zero hp.absolutelyContinuous hS ha hm hi hD hn
  have he := volumeDensity_change hp.absolutelyContinuous hS ha hm hi hD hn
  rw [hmap] at hac he
  refine ⟨hac, ?_⟩
  filter_upwards [hπ.ae_fst he, hπ.ae_fst (hp.ae_volumeDensity_eq isCompact_Icc), hπ.ae_fst ha,
    hr.ae] with z hz hvol hzS hreg
  have ez : point s z = W z.1 := by unfold W T; rw [hreg.1]
  rw [← hvol, hz, abs_of_pos (hdet z.1 hzS), det_linear, ez]

/-- The logarithm of the density at the interpolation point does not exceed
the chord joining the logarithms of the two endpoint densities. -/
theorem Regular.log_volumeDensity_le (hr : Regular (Icc a d) c π)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν) (hc : Smooth c)
    (ho : IsOptimal μ ν (cost c) π) (hs : s ∈ Icc 0 1) :
    ∀ᵐ z ∂π, 0 < volumeDensity (π.map (point s)) (point s z) ∧
      Real.log (volumeDensity (π.map (point s)) (point s z)) ≤
        (1 - s) * Real.log (p z.1) + s * Real.log (q z.2) := by
  have hπ := ho.toIsPlan
  have := hπ.probability
  have hm := hπ.ae_prod (hp.ae_mem measurableSet_Icc) (hq.ae_mem measurableSet_Icc)
  have hseg := hr.segment hp hq hc ho hs
  have hrpos := ae_of_ae_map (continuous_point s).measurable.aemeasurable
    (ae_volumeDensity_pos hseg.1)
  filter_upwards [hm, hr.ae, hr.jacobian hp hq hc ho, hseg.2, hrpos]
    with z hz hreg hj he hr'
  have ha : ∀ i, 0 < weight c z i := fun _ => hc.pos _
  have hpd := hreg.2.2.2.2.2
  have hl := congrArg Real.log hj
  have hw := congrArg Real.log he
  rw [Real.log_mul (det_pos ha hpd).ne' (hq.pos _ hz.2).ne'] at hl
  rw [Real.log_mul (mix_det_pos ha hpd hs).ne' hr'.ne'] at hw
  refine ⟨hr', ?_⟩
  linarith only [hw, le_log_det_mix ha hpd hs, congrArg (fun t => s * t) hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
