module

public import ONModel3D.StatisticalMechanics.LayerChain.Entropy
public import ONModel3D.StatisticalMechanics.LayerChain.Surface
import Mathlib.Tactic.Ring

/-! Entropy comparison on a common window, center-plane/short.md,
lines 14–24. Both the trial density and the exponential test are read
from the window, while the core energy never sees a crossing bond. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory PhaseDiagram.Pressure

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integral_le_surface (r : ℕ) (q : C(SpinConfiguration N, ℝ))
    (τ : SpinConfiguration N) (hq : ∀ σ, 0 < q σ)
    (hdep : DependsOn (⇑q) (box (r+1) : Set Site)) (hg : IsGibbsState β ν)
    (hμ : ∀ F : C(Pattern N (box (r+1)), ℝ),
      (∫ σ, observe F σ ∂μ.toMeasure) =
        ∫ x, F x * q (fillRegion (box (r+1)) τ x) ∂reference N (box (r+1)))
    (hlog : (∫ σ, Real.log (q σ) ∂μ.toMeasure) = ∫ σ, Real.log (q σ) ∂ν.toMeasure)
    (hE : (∫ σ, energy N (core r) σ ∂μ.toMeasure) =
      ∫ σ, energy N (core r) σ ∂ν.toMeasure)
    (H : SpinConfiguration N → ℝ) (hc : Continuous H)
    (hd : DependsOn H (box (r+1) : Set Site))
    (hexp : (∫ σ, Real.exp (H σ) ∂ν.toMeasure) ≤ 1) :
    (∫ σ, H σ ∂μ.toMeasure) ≤ 620 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  let Λ := box (r+1)
  let R (σ : SpinConfiguration N) : Pattern N Λ := fun i => σ i.val
  let fill : C(Pattern N Λ, SpinConfiguration N) := ⟨_, continuous_fill Λ τ⟩
  let Q := q.comp fill
  let T : C(Pattern N Λ, ℝ) := ⟨fun x => H (fill x), hc.comp fill.continuous⟩
  let E : C(Pattern N Λ, ℝ) := ⟨fun x => β * energy N (core r) (fill x) - Real.log (Z β Λ τ),
    (continuous_const.mul ((energy N (core r)).continuous.comp fill.continuous)).sub
      continuous_const⟩
  have hr : Continuous R := continuous_pi fun i => continuous_apply i.val
  have hmap (ρ : ProbabilityMeasure (SpinConfiguration N)) {f : Pattern N Λ → ℝ}
      (hf : Continuous f) : (∫ x, f x ∂ρ.toMeasure.map R) = ∫ σ, f (R σ) ∂ρ.toMeasure :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  have he (σ : SpinConfiguration N) (i : Site) (hi : i ∈ (Λ : Set Site)) :
      fill (R σ) i = σ i := by
    change fillRegion Λ τ (R σ) i = _
    rw [fillRegion, dite_eq_left (show i ∈ Λ from hi)]
  have hQ (σ : SpinConfiguration N) : Q (R σ) = q σ := hdep (he σ)
  have hT (σ : SpinConfiguration N) : T (R σ) = H σ := hd (he σ)
  have hcore (σ : SpinConfiguration N) : energy N (core r) (fill (R σ)) = energy N (core r) σ := by
    have hh : fillRegion Λ σ (R σ) = σ := by funext i; simp [fillRegion, R]
    exact (energy_core_eq r τ σ (R σ)).trans (congrArg (energy N (core r)) hh)
  have henergy (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (∫ x, E x ∂ρ.toMeasure.map R) =
        β * (∫ σ, energy N (core r) σ ∂ρ.toMeasure) - Real.log (Z β Λ τ) := by
    rw [hmap ρ E.continuous]
    simp only [E, ContinuousMap.coe_mk, hcore]
    rw [integral_sub (((energy N (core r)).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _)).const_mul β) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hread : (∫ x, T x ∂μ.toMeasure.map R) = ∫ σ, H σ ∂μ.toMeasure := by
    rw [hmap μ T.continuous]
    simp only [hT]
  rw [← hread]
  refine (integral_le_two_mul (μ.toMeasure.map R) (ν.toMeasure.map R) (reference N Λ)
    Q (windowDensity N Λ (β, ν)) E T (fun x => hq (fill x)) (windowDensity_pos β ν)
    (fun F => (hmap μ F.continuous).trans (hμ F))
    (fun F => (hmap ν F.continuous).trans (integral_windowDensity (resamplesWindow_of_gibbs hg Λ) F))
    ?_ ?_ (K := 310 * |β| * ((box (r+1) \ box r).card : ℝ)) ?_ ?_).trans_eq (by ring)
  · have hcl := Q.continuous.log (fun x => (hq (fill x)).ne')
    rw [hmap μ hcl, hmap ν hcl]
    simpa only [hQ] using hlog
  · rw [henergy, henergy, hE]
  · intro x
    have hrx : R (fill x) = x := by
      funext i
      change fillRegion Λ τ x i.val = _
      rw [fillRegion, dite_eq_left i.property]
    have hh := log_windowDensity_surface β r ν (fill x) τ
    change |Real.log (windowDensity N Λ (β, ν) (R (fill x))) - E x| ≤ _ at hh
    rwa [hrx] at hh
  · rw [hmap ν T.continuous.rexp]
    simpa only [hT] using hexp

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
