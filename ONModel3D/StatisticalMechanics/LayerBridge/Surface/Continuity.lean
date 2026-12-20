module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Gap
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Weak continuity and simultaneous translations of the two-sample
quantity in os/vector/surface.md, lines 42–52, equation (3). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory LayerChain Prism

variable {N : ℕ+} {β : ℝ}

theorem continuous_charge (N : ℕ+) (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β)
    (r : ℕ) (t : ℤ) : Continuous (Function.uncurry (charge (N := N) k B hβ r t)) := by
  let G : C(SpinConfiguration N × SpinConfiguration N,ℝ) :=
    ⟨_, continuous_gap N k B hβ r t⟩
  refine ((ProbabilityMeasure.continuous_integral_continuousMap G).comp
    ProbabilityMeasure.continuous_prod).congr ?_
  intro p
  exact integral_prod (μ := p.1.toMeasure) (ν := p.2.toMeasure) (⇑G)
    (G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

private theorem integral_translate_pair (x : Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N → SpinConfiguration N → ℝ} (hc : Continuous (Function.uncurry F)) :
    (∫ σ, ∫ τ, F σ τ ∂(translate x ν).toMeasure ∂(translate x μ).toMeasure) =
      ∫ σ, ∫ τ, F (shift x σ) (shift x τ) ∂ν.toMeasure ∂μ.toMeasure := by
  have hi : Continuous fun σ => ∫ τ, F σ τ ∂(translate x ν).toMeasure := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := (translate x ν).toMeasure)
        (f := F) hc isCompact_univ
  rw [integral_translate x μ hi]
  apply integral_congr_ae
  filter_upwards with σ
  exact integral_translate x ν (F := F (shift x σ))
    (hc.comp ((continuous_const (y := shift x σ)).prodMk continuous_id'))

theorem charge_move (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (x : Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    charge k (move x B) hβ r t μ ν = charge k B hβ r t (translate x μ) (translate x ν) := by
  unfold charge
  rw [integral_translate_pair x μ ν (continuous_gap N k B hβ r t)]
  simp only [gap_move]

theorem gap_offset (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (σ τ : SpinConfiguration N) :
    gap k B hβ r t σ τ =
      gap k B hβ r 0 (shift (Pi.single k t) σ) (shift (Pi.single k t) τ) := by
  simp only [gap, middleLog, rowAt, shiftRead_shift, ← Pi.single_add, zero_add,
    show (1:ℤ) + r + t = t + 1 + r by omega,
    show ((2*r:ℕ):ℤ) + 2 + t = t + (2*r:ℕ) + 2 by omega]

theorem charge_offset (k : Fin 3) (B : Finset Site) (hβ : 0 ≤ β) (r : ℕ) (t : ℤ)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    charge k B hβ r t μ ν =
      charge k B hβ r 0 (translate (Pi.single k t) μ) (translate (Pi.single k t) ν) := by
  unfold charge
  rw [integral_translate_pair _ μ ν (continuous_gap N k B hβ r 0)]
  exact integral_congr_ae (ae_of_all _ fun σ =>
    integral_congr_ae (ae_of_all _ fun τ => gap_offset k B hβ r t σ τ))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
