module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Direction
import Mathlib.MeasureTheory.Function.L2Space

/-! A centered spin component has a positive spectral mass or vanishes
almost surely at the origin. In the latter case stationarity makes the
same component vanish simultaneously at all sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory
open scoped InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open Critical (RealTest)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {b : SpinSpace N}

def probe (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) : C(Spin N,ℝ) :=
  ⟨fun s => ⟪b,s.val - magnetization ν⟫_ℝ,
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.sub continuous_const)⟩

theorem probe_apply (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) (s : Spin N) :
    probe ν b s = ⟪b,s.val - magnetization ν⟫_ℝ := rfl

theorem probe_mean (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) :
    (∫ σ, probe ν b (σ 0) ∂ν.toMeasure) = 0 := by
  have hi : Integrable (fun σ => (σ 0).val - magnetization ν) ν.toMeasure :=
    (integrable_spin ν 0).sub (integrable_const _)
  simp only [probe_apply]
  rw [integral_inner hi, integral_sub (integrable_spin ν 0) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  rw [magnetization, sub_self, inner_zero_right]

def mass (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) : ℝ :=
  corr ν (probe ν b) 0

theorem mass_eq_integral (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) :
    mass ν b = ∫ σ, (probe ν b (σ 0))^2 ∂ν.toMeasure := by
  simp only [mass, corr, sq]

theorem mass_nonneg (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) :
    0 ≤ mass ν b := by
  rw [mass_eq_integral]
  exact integral_nonneg fun _ => sq_nonneg _

def unitProbe (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N) : C(Spin N,ℝ) :=
  (Real.sqrt (mass ν b))⁻¹ • probe ν b

theorem unitProbe_apply (ν : ProbabilityMeasure (SpinConfiguration N)) (b : SpinSpace N)
    (s : Spin N) : unitProbe ν b s = (Real.sqrt (mass ν b))⁻¹ * probe ν b s := rfl

theorem normalized_unitProbe (hm : 0 < mass ν b) : Normalized ν (unitProbe ν b) := by
  constructor
  · simp only [unitProbe_apply, integral_const_mul, probe_mean, mul_zero]
  · simp only [unitProbe_apply, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hm.le,
      ← mass_eq_integral, inv_mul_cancel₀ hm.ne']

theorem corr_probe_eq (hm : 0 < mass ν b) :
    corr ν (probe ν b) = fun x => mass ν b * corr ν (unitProbe ν b) x := by
  funext x
  simp only [corr, unitProbe_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  rw [mul_mul_mul_comm (Real.sqrt (mass ν b))⁻¹, ← sq, inv_pow, Real.sq_sqrt hm.le,
    mul_inv_cancel_left₀ hm.ne']

theorem exists_normalized_probe (hm : 0 < mass ν b) :
    ∃ A : C(Spin N,ℝ), Normalized ν A ∧
      corr ν (probe ν b) = fun x => mass ν b * corr ν A x :=
  ⟨unitProbe ν b, normalized_unitProbe hm, corr_probe_eq hm⟩

theorem probe_ae_zero (hm : mass ν b = 0) :
    ∀ᵐ σ ∂ν.toMeasure, probe ν b (σ 0) = 0 := by
  have hi : Integrable (fun σ => (probe ν b (σ 0))^2) ν.toMeasure :=
    (((probe ν b).continuous.comp (continuous_apply 0)).pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp
    ((mass_eq_integral ν b).symm.trans hm)
  filter_upwards [hz] with σ hσ
  exact sq_eq_zero_iff.mp hσ

theorem corr_probe_zero (hm : mass ν b = 0) : corr ν (probe ν b) = 0 := by
  funext x
  apply integral_eq_zero_of_ae
  filter_upwards [probe_ae_zero hm] with σ hσ
  rw [hσ, zero_mul]
  rfl

theorem probe_ae_all_zero (ht : IsTranslationInvariant ν) (hm : mass ν b = 0) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ x : Site, probe ν b (σ x) = 0 := by
  apply ae_all_iff.mpr
  intro x
  simpa only [add_zero] using (ht x).quasiMeasurePreserving.ae (probe_ae_zero hm)

theorem fluctuation_direction_eq_tsum (ν : ProbabilityMeasure (SpinConfiguration N))
    (b : SpinSpace N) (r : Scale) (f : RealTest) (σ : SpinConfiguration N) :
    fluctuation (magnetization ν) r σ (directionTest b f) =
      ∑' x : Site, r.val ^ (-(5 : ℝ) / 2) * (f (samplePoint r x) * probe ν b (σ x)) := by
  have hs : HasSum (fun x => atom (magnetization ν) r σ x (directionTest b f))
      (fluctuation (magnetization ν) r σ (directionTest b f)) :=
    (hasSum_atom _ _ _).mapL (ContinuousLinearMap.applyₗ ℝ (RingHom.id ℝ) (directionTest b f))
  rw [← hs.tsum_eq]
  simp only [atom_apply, directionTest_apply, real_inner_smul_left, probe_apply]

theorem fluctuation_ae_zero_of_mass_zero (ht : IsTranslationInvariant ν) (hm : mass ν b = 0) :
    ∀ᵐ σ ∂ν.toMeasure, ∀ (r : Scale) (f : RealTest),
      fluctuation (magnetization ν) r σ (directionTest b f) = 0 := by
  filter_upwards [probe_ae_all_zero ht hm] with σ hσ r f
  simp only [fluctuation_direction_eq_tsum, hσ, mul_zero, tsum_zero]

theorem integral_fluctuation_sq_zero_of_mass_zero (ht : IsTranslationInvariant ν)
    (hm : mass ν b = 0) (r : Scale) (f : RealTest) :
    (∫ σ, (fluctuation (magnetization ν) r σ (directionTest b f))^2 ∂ν.toMeasure) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [fluctuation_ae_zero_of_mass_zero ht hm] with σ hσ
  simp [hσ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
