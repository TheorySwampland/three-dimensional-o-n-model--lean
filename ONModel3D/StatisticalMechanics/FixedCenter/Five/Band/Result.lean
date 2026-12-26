module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Source
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Trace
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Scale

/-! Two independent copies of a one-site observable, `centerstep/repeat.md` and
`centerstep/band.md`. A quadratic majorant at the chosen source scale lets one
apply the Gaussian square estimate with a single massive Green function. This
regularizes the low and intermediate bands together while retaining the inverse
Laplacian bound at high frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem pair_pos {k : ℕ} {F : Spin N → ℝ} (hF : Continuous F)
    (μ : Measure (DyadicTorus k → Spin N)) [IsProbabilityMeasure μ] (t : ℝ) :
    0 < ∫ σ, ∫ η, Real.exp (t * ⟪reading F σ, reading F η⟫_ℝ) ∂μ ∂μ := by
  have hc : Continuous fun z : (DyadicTorus k → Spin N) × (DyadicTorus k → Spin N) =>
      Real.exp (t * ⟪reading F z.1, reading F z.2⟫_ℝ) :=
    ((((continuous_reading hF).comp continuous_fst).inner
      ((continuous_reading hF).comp continuous_snd)).const_mul t).rexp
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ) (.of_compactSpace _)
  exact (integral_exp_pos hi).trans_eq (integral_prod _ hi)

/-- The product observable has pressure exponent `4r / (2+r)`. Each fixed field
has its own threshold for the volume. The constant works on the full unit interval. -/
theorem replica {β : ℝ} (hβ : 0 < β) {F : Spin N → ℝ} (hF : Continuous F)
    (hg : PolynomialField.Dominated β F)
    (hp : ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      Real.log (mean (Large.action β (dyadicProjection k)) (fun σ =>
        Real.exp (s * ∑ x, F (σ x)))) ≤ C * |s| ^ Five.r * Fintype.card (DyadicTorus k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ᶠ k in atTop,
      let H := Large.action (N := N) β (dyadicProjection k)
      Real.log (mean H (fun σ => mean H (fun η => Real.exp (t * ∑ x, F (σ x) * F (η x))))) ≤
        C * t ^ (4 * Five.r / (2 + Five.r)) * Fintype.card (DyadicTorus k) := by
  obtain ⟨D, hD, hd⟩ := hp
  obtain ⟨A, B, hA, hB, hsource⟩ := source_cost hβ.le hF hg hD hd
  obtain ⟨C, hC, hc⟩ := exists_scale hA hB
  refine ⟨C, hC, fun t ht ht' => ?_⟩
  obtain ⟨τ, ρ, hτ, hρ, he, hsmall, hbound⟩ := hc t ht ht'
  filter_upwards [hsource τ hτ, eventual_trace_square hρ] with k hk htr
  obtain ⟨S, hS, hs⟩ := exists_resolvent (sq_pos_of_pos hρ) k
  rw [he] at hk
  have hb := resolvent_bounds (sq_pos_of_pos hρ) hs
  have h := pair_cost (continuous_reading hF) (hk S hs) hB.le hS
    (fun v => (hb v).1) (fun v => (hb v).2) hsmall
  have hlog := (Real.log_le_iff_le_exp
    (pair_pos hF (torusLaw N β (dyadicProjection k)).toMeasure t)).mpr h
  simpa only [Large.Angle.mean_action, PiLp.inner_apply, Real.inner_apply, reading] using
    hlog.trans (hbound _ _ (by positivity) (htr S hS hs))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
