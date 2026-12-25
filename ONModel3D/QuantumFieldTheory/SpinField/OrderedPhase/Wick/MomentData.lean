module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MomentContinuity
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReflectShift

/-! Moment identities for finite words in every subsequential field limit.
The grid identifications from Rotation.Positive apply to words of arbitrary
degree, with all tests on the strict positive side for positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open Filter MeasureTheory QFTInfra.Foundation
open Critical (HasCubicSymmetry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive axisReflection diagonalReflection)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (reflectSite negativeDiagonalSite negativeDiagonalSite_apply)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R : ℕ → Scale} {μ : FieldLaw N}

private theorem mirror_properties (hr : IsReflectionPositiveState ν.toMeasure) (w : Normal) :
    MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ w.mirror.site) ν.toMeasure ν.toMeasure ∧
      ReflectionPositive ν.toMeasure {x | 0 < w.mirror.height x} w.mirror.site := by
  cases w with
  | axis i =>
    have he : ⇑(Normal.axis i).mirror.site = axisReflection i 0 := by
      change ⇑(reflectSite i) = axisReflection i 0
      funext x
      simp [axisReflection,reflectSite]
    rw [he]
    refine ⟨HasCubicSymmetry.axis hr.cubic hr.stationary i 0,?_⟩
    intro A hA hsub
    apply hr.axis i 0 A hA
    intro x hx
    have hh : 0 < x i := hsub hx
    change 0 ≤ 2 * x i
    omega
  | diagonal i j hij =>
    have he : ⇑(Normal.diagonal i j hij).mirror.site = diagonalReflection i j 1 0 := by
      change ⇑(negativeDiagonalSite i j) = diagonalReflection i j 1 0
      funext x k
      simp [negativeDiagonalSite_apply i j hij,diagonalReflection]
    rw [he]
    refine ⟨HasCubicSymmetry.diagonal hr.cubic hr.stationary i j hij 1 (.inl rfl) 0,?_⟩
    intro A hA hsub
    apply hr.diagonal i j hij 1 (.inl rfl) 0 A hA
    intro x hx
    have hh : 0 < x i + x j := hsub hx
    change 0 ≤ x i + 1 * x j
    omega

private theorem mirror_sample (w : Normal) (r : Scale) (x : Site) :
    samplePoint r (w.mirror.site x) = w.mirror.reflect (samplePoint r x) := by
  rw [samplePoint_eq_latticePoint,samplePoint_eq_latticePoint,w.mirror.reflect_grid]

/-- Reflection symmetry and positivity do not depend on the normalization of the
lattice field. Continuity and translation invariance are kept as hypotheses. -/
theorem momentData_of_scaled {s : ℕ → ℝ} {v : SpinSpace N}
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : HasFieldLimit atTop (fun n => ν.map (fun σ => s n • fluctuation v (R n) σ)) μ)
    (hc : ∀ n, Continuous (fun f : Fin n → SpinTest N => mixedMoment μ f))
    (ht : ∀ (x : Point 2) {n : ℕ} (f : Fin n → SpinTest N),
      mixedMoment μ (fun i => spatialShift x (f i)) = mixedMoment μ f) :
    MomentData μ := by
  refine ⟨fun n f => (hl.2 n f).1,hc,ht,?_,?_⟩
  · intro w a b
    have h := integral_reflectedPolynomial_symm_scaled (mirror_properties hr w).1
      w.mirror.reflect_involutive (mirror_sample w) hl
      (fun _ : Fin 1 => 1) (n := fun _ => a.n) (fun _ => a.test) (fun _ => (a.flip w).test)
      (fun _ : Fin 1 => 1) (m := fun _ => b.n) (fun _ => b.test) (fun _ => (b.flip w).test)
      (fun _ => a.flip_apply w) (fun _ => b.flip_apply w)
    simpa only [wordPair,Word.read,fieldPolynomial,Fin.sum_univ_one,one_mul] using! h.symm
  · intro w I _ c a ha
    have hside (k : ℕ) (i : I) (j : Fin (a i).n) (x : Site)
        (hx : x ∉ {x | 0 < w.mirror.height x}) : (a i).test j (samplePoint (R k) x) = 0 := by
      have hh : w.mirror.height x ≤ 0 := le_of_not_gt hx
      apply (ha i).2
      rw [← w.mirror_level,samplePoint_eq_latticePoint,w.mirror.level_grid]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (R k).property.le) (by exact_mod_cast hh)
    have hp := integral_reflectedPolynomial_nonneg_scaled (mirror_properties hr w).2
      w.mirror.reflect_involutive (mirror_sample w) hl c (n := fun i => (a i).n)
      (fun i => (a i).test) (fun i => ((a i).flip w).test) (fun i => (ha i).1)
      (.of_forall hside) (fun i => (a i).flip_apply w)
    have hsum := integral_fieldPolynomial_mul (μ := μ) (fun n f => (hl.2 n f).1)
      c (n := fun i => (a i).n) (fun i => (a i).test)
      c (m := fun i => (a i).n) (fun i => ((a i).flip w).test)
    simpa only [wordPair_eq,Word.flip] using hp.trans_eq hsum

theorem momentData_of_limit (he : InfraredControl β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    MomentData μ :=
  momentData_of_scaled hr (fieldLimit_one_smul hl) (continuous_mixedMoment he hβ hR hl)
    (fun x _ f => mixedMoment_spatialShift he hβ rfl hR hl x f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
