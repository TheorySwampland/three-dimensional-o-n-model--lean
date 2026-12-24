module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Curvature
public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Soft

/-! At zero magnetization the response coefficient of a coordinate rotation
is at most the curvature at every transverse frequency and at most the pressure
increase of every rotation. It vanishes when one of these has zero as a limit
point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory
open FixedCenter.Large (stiffness side bulkRate)
open scoped Topology

variable {N : ℕ+} {β r : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p q : Fin N}

/-- The coefficient is at most the curvature at every transverse frequency. -/
theorem response_le_bulkStiffness (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) {d : ℕ} (hd : 2 ≤ d) :
    r ≤ Merge.bulkStiffness β p q d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨z, h1, h2⟩ := ((frequently_of_section (Merge.eventually_stiffness_lt hβ.le hpq
    (q := d) (lt_add_of_pos_right _ (half_pos hε)))).and_eventually
      (response_le_stiffness hβ hz ht hg hpq h hd (half_pos hε))).exists
  linarith only [h1, h2]

/-- The coefficient is at most the pressure increase of every rotation. -/
theorem response_le_bulkRate (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) {t : ℝ} (h0 : 0 < t)
    (h1 : t ≤ 1) : r ≤ bulkRate β p q t := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨d, hd, hs⟩ := exists_stiffness_le hβ.le hpq h0 h1 (half_pos hε)
  obtain ⟨z, h2, h3⟩ := ((frequently_of_section hs).and_eventually
    (response_le_stiffness hβ hz ht hg hpq h hd (half_pos hε))).exists
  linarith only [h2, h3]

/-- The coefficient vanishes if the curvature has zero as a limit point. -/
theorem response_eq_zero_of_soft (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) (hs : IsSoft β p q) :
    r = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (response_nonneg hβ (isPhase_isotropic hβ hz ht hg).1 (basicRotation_skew p q) h)
  obtain ⟨d, hd, hf⟩ := hs (ε / 2) (half_pos hε)
  obtain ⟨z, h1, h2⟩ := (hf.and_eventually (response_le_stiffness hβ hz ht hg hpq h hd
    (half_pos hε))).exists
  linarith only [h1, h2]

/-- Vanishing curvature at low frequencies gives a vanishing coefficient. -/
theorem response_eq_zero_of_bulkStiffness (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r)
    (hs : Tendsto (Merge.bulkStiffness β p q) atTop (𝓝 0)) : r = 0 :=
  response_eq_zero_of_soft hβ hz ht hg hpq h (isSoft_of_tendsto_bulkStiffness hβ.le hpq hs)

/-- Vanishing pressure increase of small rotations gives a vanishing coefficient. -/
theorem response_eq_zero_of_bulkRate (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r)
    (hs : Tendsto (bulkRate β p q) (𝓝[>] 0) (𝓝 0)) : r = 0 :=
  response_eq_zero_of_soft hβ hz ht hg hpq h (isSoft_of_tendsto_bulkRate hβ.le hpq hs)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
