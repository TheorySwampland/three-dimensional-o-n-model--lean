module

public import ONModel3D.StatisticalMechanics.LayerBridge.Reverse
public import ONModel3D.StatisticalMechanics.LayerBridge.Move

/-! The part of an endpoint cost that depends on the observed configuration.
The first-row entropy is kept separate, as in ising-ii/lateral.md,
lines 46–55 and 68–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism LayerChain

variable {N : ℕ+} {β : ℝ}

def logPower (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (σ τ : SpinConfiguration N) : ℝ :=
  Real.log (power (spin N B hβ) r (fun i => σ i.val) (fun i => τ i.val))

theorem continuous_logPower (N : ℕ+) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) :
    Continuous (Function.uncurry (logPower (N := N) B hβ r)) := by
  have hc : Continuous (fun σ : SpinConfiguration N => fun i : ↥B => σ i.val) :=
    continuous_pi fun i => continuous_apply i.val
  have h := ((continuous_power (spin N B hβ) r).log
    (fun p => (power_pos (spin N B hβ) r p.1 p.2).ne')).comp
      ((hc.comp (continuous_fst (Y := SpinConfiguration N))).prodMk (hc.comp continuous_snd))
  simpa only [Function.comp_def, Function.uncurry_def, logPower] using h

theorem logPower_move (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (x : Site)
    (σ τ : SpinConfiguration N) :
    logPower (move x B) hβ r σ τ = logPower B hβ r (shift x σ) (shift x τ) := by
  have hm (ω : SpinConfiguration N) : (fun i : ↥(move x B) => ω i.val) =
      movePattern N x B (fun i => shift x ω i.val) := cut_move x (Finset.Subset.refl _) ω
  rw [logPower, hm σ, hm τ, power_move]
  rfl

def score (B : Finset Site) (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : ℕ) : C(SpinConfiguration N, ℝ) :=
  ⟨fun σ => logPower B hβ (2*r+1) σ σ / 2 - ∫ τ, logPower B hβ r σ τ ∂ν.toMeasure, by
    have hd : Continuous (fun σ : SpinConfiguration N => logPower B hβ (2*r+1) σ σ) := by
      simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
        (continuous_logPower N B hβ (2*r+1)).comp (continuous_id.prodMk continuous_id)
    refine (hd.div_const _).sub ?_
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := ν.toMeasure)
        (continuous_logPower N B hβ r) isCompact_univ⟩

theorem score_apply (B : Finset Site) (hβ : 0 ≤ β) (ν : ProbabilityMeasure (SpinConfiguration N))
    (r : ℕ) (σ : SpinConfiguration N) :
    score B hβ ν r σ =
      logPower B hβ (2*r+1) σ σ / 2 - ∫ τ, logPower B hβ r σ τ ∂ν.toMeasure := rfl

theorem score_move (B : Finset Site) (hβ : 0 ≤ β) {ν : ProbabilityMeasure (SpinConfiguration N)}
    (ht : IsTranslationInvariant ν) (r : ℕ) (x : Site) (σ : SpinConfiguration N) :
    score (move x B) hβ ν r σ = score B hβ ν r (shift x σ) := by
  have hc : Continuous (logPower B hβ r (shift x σ)) := by
    simpa only [Function.comp_def, Function.uncurry_def, id_eq] using
      (continuous_logPower N B hβ r).comp
        ((continuous_const (y := shift x σ)).prodMk continuous_id)
  have hi := integral_translate x ν hc
  rw [(translationInvariant_iff _).mp ht] at hi
  simp only [score_apply, logPower_move, hi]

theorem endpoint_score (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ) (σ : SpinConfiguration N) :
    endpoint D hβ r (fun i => σ i.val) =
      score D.B hβ D.μ r σ + meanLog D D.marginal / 2 := by
  let f := power (spin N D.B hβ) r (fun i => σ i.val)
  have hi : (∫ τ, logPower D.B hβ r σ τ ∂D.μ.toMeasure) = meanLog D f :=
    integral_windowDensity (resamplesWindow_of_gibbs D.gibbs D.B)
      ⟨fun y => Real.log (f y), f.continuous.log fun y =>
        (power_pos (spin N D.B hβ) r (fun i => σ i.val) y).ne'⟩
  rw [endpoint_apply, score_apply, hi]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
