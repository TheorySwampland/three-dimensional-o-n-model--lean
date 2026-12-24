module

public import ONModel3D.Definition.HomogeneousField
public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase

/-! The zero-field state with maximal magnetization in a given direction.
It is the only stationary Gibbs state with this mean and it is pure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

/-- The longest mean spin along the unit vector `e`. -/
def zeroMean (β : ℝ) (e : Spin N) : MagnetizationSphere N β :=
  ⟨spontaneousMagnetization N β • e.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]⟩

theorem existsUnique_zero (hβ : 0 < β) (e : Spin N) :
    ∃! μ : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
        magnetization μ = spontaneousMagnetization N β • e.val :=
  unique_stationary_at_maximum hβ (zeroMean β e)

/-- The selected state at zero field. Its values at `β ≤ 0` play no role. -/
def zeroState (β : ℝ) (e : Spin N) : ProbabilityMeasure (SpinConfiguration N) :=
  if hβ : 0 < β then maximalPhase hβ (zeroMean β e) else
    ⟨Measure.dirac fun _ => e, inferInstance⟩

theorem zeroState_eq (hβ : 0 < β) (e : Spin N) :
    zeroState β e = maximalPhase hβ (zeroMean β e) := dite_eq_left hβ

theorem zeroState_spec (hβ : 0 < β) (e : Spin N) :
    IsTranslationInvariant (zeroState β e) ∧ IsGibbsState β (zeroState β e) ∧
      magnetization (zeroState β e) = spontaneousMagnetization N β • e.val := by
  rw [zeroState_eq hβ]
  exact maximalPhase_spec hβ _

theorem zeroState_iff (hβ : 0 < β) (e : Spin N) (μ : ProbabilityMeasure (SpinConfiguration N)) :
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
      magnetization μ = spontaneousMagnetization N β • e.val ↔ μ = zeroState β e :=
  ⟨fun h => (existsUnique_zero hβ e).unique h (zeroState_spec hβ e),
    fun h => h ▸ zeroState_spec hβ e⟩

theorem zeroState_pure (hβ : 0 < β) (e : Spin N) : IsPureGibbsState β (zeroState β e) := by
  rw [zeroState_eq hβ]
  exact maximalPhase_pure hβ _

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
