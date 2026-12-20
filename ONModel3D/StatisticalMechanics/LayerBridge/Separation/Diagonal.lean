module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Density
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Row
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Accounting

/-! The reverse order of the relative entropy matters. Use three
copies of the lower reference for the numerator and two copies of
the upper one for the denominator, os/vector/bridge.md, lines 97–118. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open Prism LayerChain

variable {N : ℕ+} {k : Fin 3} {β : ℝ} {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {B : Finset Site} {i j l : ℤ}
variable {L r : ℕ} {t : ℤ}

theorem Rows.log_diagonal (D : Rows μ k (face k L) t (t+1+r) (t+(2*r:ℕ)+2))
    (hβ : 0 ≤ β) (hg : IsGibbsState β μ) (x y : Pattern N (face k L)) :
    Real.log (D.triple (x,y,x)) ≤
      wallCost β k L r + Real.log (D.pair (x,x)) +
        Real.log (bridge (spin N (face k L) hβ) r (x,y,x)) := by
  have he := Real.log_le_log (D.triple_pos _) (D.triple_le hβ hg x y x)
  rwa [Real.log_mul (mul_pos (Real.exp_pos _) (D.pair_pos _)).ne' (bridge_pos _ _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (D.pair_pos _).ne',Real.log_exp] at he

/-- A common comparison of the three-row and the two-row densities, needed
only on pairs of typical row configurations. The functions are logarithms
of densities relative to the product sphere measure. -/
structure Comparison (β : ℝ) (D : Rows μ k B i j l) (E ε : ℝ) where
  lower : Pattern N B → ℝ
  upper : Pattern N B → ℝ
  lower_int : Integrable lower (rowLaw B μ).toMeasure
  upper_int : Integrable upper (rowLaw B μ).toMeasure
  numerator : ∀ᵐ x ∂(rowLaw B μ).toMeasure, ∀ᵐ y ∂(rowLaw B μ).toMeasure,
    lower x + lower y + lower x - E ≤ Real.log (D.triple (x,y,x))
  denominator : ∀ᵐ x ∂(rowLaw B μ).toMeasure,
    Real.log (D.pair (x,x)) ≤ upper x + upper x + E
  lower_entropy : (∫ x, Real.log (windowDensity N B (β,μ) x) - lower x
    ∂(rowLaw B μ).toMeasure) ≤ ε
  upper_entropy : 0 ≤ ∫ x, Real.log (windowDensity N B (β,μ) x) - upper x
    ∂(rowLaw B μ).toMeasure

private theorem continuous_log_ratio (D : Stack N) (hβ : 0 ≤ D.β) (r : ℕ) :
    Continuous (fun x => ∫ y, Real.log (D.marginal y) -
      Real.log (bridge (spin N D.B hβ) r (x,y,x)) ∂(rowLaw D.B D.μ).toMeasure) := by
  let A := spin N D.B hβ
  have hc : Continuous fun p : D.Row × D.Row =>
      Real.log (D.marginal p.2) - Real.log (bridge A r (p.1,p.2,p.1)) :=
    ((D.marginal.continuous.comp continuous_snd).log (fun p => (D.marginal_pos p.2).ne')).sub
      (((bridge A r).continuous.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst))).log
          (fun p => (bridge_pos A r (p.1,p.2,p.1)).ne'))
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := (rowLaw D.B D.μ).toMeasure)
      (f := fun x y => Real.log (D.marginal y) - Real.log (bridge A r (x,y,x))) hc isCompact_univ

theorem Comparison.bound {D : Rows μ k (face k L) t (t+1+r) (t+(2*r:ℕ)+2)} {E ε : ℝ}
    (h : Comparison β D E ε) (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    reverseEntropy (face k L) hβ μ r ≤ wallCost β k L r + 2 * E + 3 * ε := by
  obtain ⟨ρ,hρ⟩ := exists_gibbs N 0
  let T := cubeStack k L ht hg hρ
  let A := spin N (face k L) hβ
  have he := reverseEntropy_rowLaw T hβ r
  refine he.trans_le (accounting (rowLaw (face k L) μ).toMeasure
    (p := fun x => Real.log (T.marginal x)) (u := h.lower) (v := h.upper)
    (m := fun x y => Real.log (bridge A r (x,y,x))) ?_ h.lower_int h.upper_int ?_ ?_
    h.upper_entropy h.lower_entropy ?_)
  · exact (T.marginal.continuous.log fun x => (T.marginal_pos x).ne').integrable_of_hasCompactSupport
      (μ := (rowLaw T.B T.μ).toMeasure) (.of_compactSpace _)
  · intro x
    exact (((bridge A r).continuous.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).log
      (fun y => (bridge_pos A r (x,y,x)).ne')).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (continuous_log_ratio T hβ r).integrable_of_hasCompactSupport
      (μ := (rowLaw T.B T.μ).toMeasure) (.of_compactSpace _)
  · filter_upwards [h.numerator,h.denominator] with x hx hx'
    filter_upwards [hx] with y hy
    exact hy.trans ((D.log_diagonal hβ hg x y).trans
      (add_le_add (add_le_add le_rfl hx') le_rfl))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
