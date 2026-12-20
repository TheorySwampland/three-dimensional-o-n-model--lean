module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cutoff

/-! Internal orthogonal symmetry at a fixed mesh. Every coordinate of a
weighted spin sum has exactly 1/N of the total second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Internal invariance can already be used before proving purity. -/
def IsSpinSymmetric (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, MeasurePreserving (rotate U) ν.toMeasure ν.toMeasure

theorem IsCriticalSpinState.symmetric (hν : IsCriticalSpinState ν) : IsSpinSymmetric ν :=
  hν.orthogonal

theorem IsSpinSymmetric.integral_rotate (hs : IsSpinSymmetric ν)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {g : SpinConfiguration N → ℝ} (hc : Continuous g) :
    (∫ σ, g (rotate U σ) ∂ν.toMeasure) = ∫ σ, g σ ∂ν.toMeasure := by
  rw [← integral_map (hs U).aemeasurable hc.aestronglyMeasurable, (hs U).map_eq]

theorem IsCriticalSpinState.integral_rotate (hν : IsCriticalSpinState ν)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) {g : SpinConfiguration N → ℝ} (hc : Continuous g) :
    (∫ σ, g (rotate U σ) ∂ν.toMeasure) = ∫ σ, g σ ∂ν.toMeasure :=
  hν.symmetric.integral_rotate U hc

theorem weightedSpin_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (S : Finset Site) (c : Site → ℝ) (σ : SpinConfiguration N) :
    weightedSpin S c (rotate U σ) = U (weightedSpin S c σ) := by
  simp only [weightedSpin, rotate, map_sum, map_smul]

theorem weightedSpin_apply (S : Finset Site) (c : Site → ℝ) (σ : SpinConfiguration N)
    (i : Fin N) :
    weightedSpin S c σ i = ∑ x ∈ S, c x * (σ x).val i := by
  change EuclideanSpace.proj i (∑ x ∈ S, c x • (σ x).val) = _
  rw [map_sum]
  rfl

theorem continuous_weightedSpin_apply (N : ℕ+) (S : Finset Site) (c : Site → ℝ) (i : Fin N) :
    Continuous fun σ : SpinConfiguration N => weightedSpin S c σ i :=
  (EuclideanSpace.proj i).continuous.comp (continuous_weightedSpin S c)

/-- Component labels may be interchanged without changing any scalar
observable of a weighted spin. -/
theorem IsSpinSymmetric.swap_integral (hs : IsSpinSymmetric ν)
    (S : Finset Site) (c : Site → ℝ) (i j : Fin N) {g : ℝ → ℝ} (hc : Continuous g) :
    (∫ σ, g (weightedSpin S c σ i) ∂ν.toMeasure) =
      ∫ σ, g (weightedSpin S c σ j) ∂ν.toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h (v : SpinSpace N) : U v j = v i := by
    change v (Equiv.swap i j j) = v i
    rw [Equiv.swap_apply_right]
  simpa only [Function.comp_apply, weightedSpin_rotate, h] using
    hs.integral_rotate U (hc.comp (continuous_weightedSpin_apply N S c j))

/-- No off-diagonal estimate is used in this identity. -/
theorem IsSpinSymmetric.integral_weightedSpin_sq (hs : IsSpinSymmetric ν)
    (ht : IsTranslationInvariant ν)
    (S : Finset Site) (c : Site → ℝ) (i : Fin N) :
    (∫ σ, (weightedSpin S c σ i)^2 ∂ν.toMeasure) = spinForm ν S c / (N : ℝ) := by
  have hi (j : Fin N) :
      Integrable (fun σ => (weightedSpin S c σ j)^2) ν.toMeasure :=
    ((continuous_weightedSpin_apply N S c j).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (j : Fin N) : (∫ σ, (weightedSpin S c σ j)^2 ∂ν.toMeasure) =
      ∫ σ, (weightedSpin S c σ i)^2 ∂ν.toMeasure :=
    hs.swap_integral S c j i (continuous_id.pow 2)
  have hsum : (∫ σ, ‖weightedSpin S c σ‖^2 ∂ν.toMeasure) = spinForm ν S c :=
    integral_norm_sq_spin_sum ht S c
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at hsum
  rw [integral_finsetSum _ (fun j _ => hi j)] at hsum
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [eq_div_iff (by positivity : (N : ℝ) ≠ 0), mul_comm]
  exact hsum

theorem IsCriticalSpinState.integral_weightedSpin_sq (hν : IsCriticalSpinState ν)
    (S : Finset Site) (c : Site → ℝ) (i : Fin N) :
    (∫ σ, (weightedSpin S c σ i)^2 ∂ν.toMeasure) = spinForm ν S c / (N : ℝ) :=
  hν.symmetric.integral_weightedSpin_sq hν.stationary S c i

theorem IsCriticalSpinState.integral_cutoff_sq (hν : IsCriticalSpinState ν)
    (a : Spacing) (i : Fin N) (f : RealTest) (S : Finset Site) :
    (∫ σ, (cutoff ν a i f S σ)^2 ∂ν.toMeasure) =
      spinForm ν S (sampleCoeff ν a f) / (N : ℝ) :=
  hν.integral_weightedSpin_sq S _ i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
