module

public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Probability
public import ONModel3D.StatisticalMechanics.LayerBridge.Marginal.Positive

/-! Transfer a two-sided comparison against exponential probes to every
nonnegative continuous test of the prescribed projection,
os/vector/patch.md, lines 58–67. Each of the two sides is linear
in the test, including when the other test vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal

open Filter
open scoped Topology

open MeasureTheory LeeYang PhaseDiagram Capacity
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge (spinProj Disc)

variable {I : Type} {N : ℕ+} {a j : Fin N} {S T : Finset I}
    {F G W : (I → Spin N) → ℝ}

variable [Fintype I] [DecidableEq I] {H : (I → Spin N) → ℝ} {c : ℝ}

omit [DecidableEq I] in
theorem Comparable.symm (h : Comparable H c F G) : Comparable H c G F := by
  unfold Comparable
  rw [mul_comm (weight H G),show (fun σ => G σ * F σ) = (fun σ => F σ * G σ)
    by funext σ; rw [mul_comm]]
  exact h

def residual (H G : (I → Spin N) → ℝ) (q : ℝ) (σ : I → Spin N) : ℝ :=
  G σ * Real.exp (H σ) * partition H - Real.exp (H σ) * (q * weight H G)

omit [DecidableEq I] in
theorem continuous_residual (hH : Continuous H) (hG : Continuous G) (q : ℝ) :
    Continuous (residual H G q) :=
  ((hG.mul hH.rexp).mul_const _).sub (hH.rexp.mul_const _)

omit [DecidableEq I] in
theorem integral_residual (hH : Continuous H) (hF : Continuous F) (hG : Continuous G)
    (q : ℝ) : (∫ σ, F σ * residual H G q σ ∂prior I N) =
      weight H (fun σ => F σ * G σ) * partition H - q * (weight H F * weight H G) := by
  have hu : Continuous (fun σ => F σ * G σ * Real.exp (H σ) * partition H) :=
    ((hF.mul hG).mul hH.rexp).mul_const _
  have hv : Continuous (fun σ => F σ * Real.exp (H σ) * (q * weight H G)) :=
    (hF.mul hH.rexp).mul_const _
  have he (σ : I → Spin N) : F σ * residual H G q σ =
      F σ * G σ * Real.exp (H σ) * partition H - F σ * Real.exp (H σ) * (q * weight H G) := by
    rw [residual,mul_sub,← mul_assoc,← mul_assoc,← mul_assoc]
  simp_rw [he]
  rw [integral_sub (hu.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hv.integrable_of_hasCompactSupport (.of_compactSpace _)),integral_mul_const,integral_mul_const,
    mul_left_comm _ q]
  rfl

theorem comparable_of_peak_left (haj : a ≠ j) (hH : Continuous H) (hG : Continuous G)
    (hF : Continuous F) (hf : ∀ σ, 0 ≤ F σ) (ho : Observed a j S F)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ τ, Comparable H c (peak a j S t τ) G) :
    Comparable H c F G := by
  constructor
  · rw [← sub_nonneg,← integral_residual hH hF hG]
    refine integral_nonneg_of_peak haj S (continuous_residual hH hG _) ?_ hF hf ho
    intro t ht τ
    rw [integral_residual hH (continuous_peak a j S ht τ) hG]
    exact sub_nonneg.mpr (h t ht τ).1
  · have hu : 0 ≤ ∫ σ, F σ * (-residual H G (Real.exp c) σ) ∂prior I N := by
      apply integral_nonneg_of_peak haj S (W := fun σ => -residual H G (Real.exp c) σ)
        (continuous_residual hH hG _).neg _ hF hf ho
      intro t ht τ
      simp only [mul_neg,integral_neg,neg_nonneg]
      rw [integral_residual hH (continuous_peak a j S ht τ) hG]
      exact sub_nonpos.mpr (h t ht τ).2
    simp only [mul_neg,integral_neg,neg_nonneg] at hu
    rw [integral_residual hH hF hG] at hu
    exact sub_nonpos.mp hu

theorem comparable_of_peaks (haj : a ≠ j) (hH : Continuous H)
    (hF : Continuous F) (hf : ∀ σ, 0 ≤ F σ) (ho : Observed a j S F)
    (hG : Continuous G) (hg : ∀ σ, 0 ≤ G σ) (hp : Observed a j T G)
    (h : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ σ τ,
      Comparable H c (peak a j S t σ) (peak a j T s τ)) : Comparable H c F G := by
  refine comparable_of_peak_left haj hH hG hF hf ho fun t ht σ => ?_
  refine Comparable.symm (comparable_of_peak_left haj hH (continuous_peak a j S ht σ)
    hG hg hp ?_)
  exact fun s hs τ => (h t s ht hs σ τ).symm

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Marginal
end
