module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Panel

/-! Same-side comparison for both angular harmonics. The two slots
may coincide and the half-space may contain fixed sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {u v : Site}

def harmonic (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (x : Site) : ℝ :=
  ∫ σ, XY.re ((XY.point (σ x) / XY.point (σ 0)) ^ n) ∂ν.toMeasure

theorem harmonic_one (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) :
    harmonic ν 1 x = twoPoint ν x := by
  rw [harmonic,twoPoint]
  apply integral_congr_ae
  filter_upwards with σ
  rw [pow_one,XY.inner_eq,← inv_div,Bridge.Position.Fold.re_inv]

theorem harmonic_two (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) :
    harmonic ν 2 x = kernel ν x := rfl

theorem pairReading_eq_harmonic (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (n : ℕ) (u v : Site) :
    pairReading ν n n u v none none = harmonic ν n (u-v) := by
  have hs : IsTranslationInvariant ν := by
    rw [free_unique hν (XY.freeState_free hβ)]
    exact XY.freeState_stationary hβ
  have hc : Continuous fun σ : SpinConfiguration 2 =>
      XY.re ((XY.point (σ (u-v)) / XY.point (σ 0)) ^ n) :=
    XY.continuous_re.comp (((XY.point.continuous.comp (continuous_apply (u-v))).div'
      (XY.point.continuous.comp (continuous_apply 0))).pow n)
  have ht := integral_translate v ν hc
  rw [(translationInvariant_iff _).mp hs v] at ht
  simpa only [harmonic,pairReading,Bridge.Position.insertion_apply,Bridge.Position.value,
    div_one,mul_one,shift,add_zero,add_sub_cancel,div_pow] using ht.symm

theorem harmonic_neg (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν) (n : ℕ) (x : Site) :
    harmonic ν n (-x) = harmonic ν n x := by
  rw [← zero_sub x,← pairReading_eq_harmonic hβ hν,pairReading,harmonic]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Bridge.Position.insertion_apply,Bridge.Position.value,div_one,mul_one,← div_pow]
  rw [← inv_div,inv_pow,Bridge.Position.Fold.re_inv]

theorem harmonic_same_side (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (F : Bridge.Position.Fold Site)
    (hL : F.Lattice) (hs : F.commonSide u v) :
    harmonic ν n (u - F.mirror v) ≤ harmonic ν n (u - v) := by
  rw [← pairReading_eq_harmonic hβ hν,← pairReading_eq_harmonic hβ hν]
  exact pairReading_le F hL hβ hν hn hn hs

theorem kernel_same_side [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (F : Bridge.Position.Fold Site) (hL : F.Lattice) (hs : F.commonSide u v) :
    kernel ν (u - F.mirror v) ≤ kernel ν (u - v) :=
  harmonic_same_side Threshold.beta_pos.le hν (.inr rfl) F hL hs

theorem twoPoint_same_side [IsBoundaryPhase β] (hν : IsFreeBoundaryState β ν)
    (F : Bridge.Position.Fold Site) (hL : F.Lattice) (hs : F.commonSide u v) :
    twoPoint ν (u - F.mirror v) ≤ twoPoint ν (u - v) := by
  simpa only [harmonic_one] using
    harmonic_same_side Threshold.beta_pos.le hν (.inl rfl) F hL hs

theorem harmonic_axis (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (i : Fin 3) (k : ℤ)
    (hs : (2*u i ≤ k ∧ 2*v i ≤ k) ∨ (k ≤ 2*u i ∧ k ≤ 2*v i)) :
    harmonic ν n (u - axisReflection i k v) ≤ harmonic ν n (u - v) := by
  rw [← Normal.axis_mirror]
  apply harmonic_same_side hβ hν hn _ (lattice_axis i k)
  simpa only [Bridge.Position.Fold.commonSide,latticeFold,Normal.axis_ht,sub_nonpos,
    sub_nonneg] using hs

theorem harmonic_diagonal (hβ : 0 ≤ β) (hν : IsFreeBoundaryState β ν)
    (hn : n = 1 ∨ n = 2) (i j : Fin 3) (h : i ≠ j) (ε : ℤ)
    (he : ε = 1 ∨ ε = -1) (k : ℤ)
    (hs : (u i + ε * u j ≤ k ∧ v i + ε * v j ≤ k) ∨
      (k ≤ u i + ε * u j ∧ k ≤ v i + ε * v j)) :
    harmonic ν n (u - diagonalReflection i j ε k v) ≤ harmonic ν n (u - v) := by
  rw [← Normal.diag_mirror i j h ε he k]
  apply harmonic_same_side hβ hν hn _ (lattice_diagonal i j h ε he k)
  simpa only [Bridge.Position.Fold.commonSide,latticeFold,Normal.diag_ht,sub_nonpos,
    sub_nonneg] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
