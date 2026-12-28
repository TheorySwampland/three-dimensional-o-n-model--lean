module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Representing a first-moment bound by a bounded density

The wall law is a probability measure. Extend the reading to its real
square-integrable space with the first-moment bound intact. Riesz
representation gives a density, and tests on measurable sets recover
the original bound almost everywhere. A bounded representative is then
chosen at every wall configuration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.WallDensity

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [AddCommGroup V] [Module ℝ V] {C : ℝ}

private def mass (f : Lp ℝ 2 μ) := ∫ ω, |f ω| ∂μ

omit [IsProbabilityMeasure μ] in
private theorem mass_smul (a : ℝ) (f : Lp ℝ 2 μ) :
    mass (a • f) = |a| * mass f := by
  rw [mass, mass, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul a f] with ω h
  rw [h, Pi.smul_apply, smul_eq_mul, abs_mul]

private theorem mass_add (f g : Lp ℝ 2 μ) :
    mass (f + g) ≤ mass f + mass g := by
  have hi (v : Lp ℝ 2 μ) : Integrable (fun ω => |v ω|) μ :=
    ((Lp.memLp v).integrable one_le_two).abs
  rw [mass, mass, mass, ← integral_add (hi f) (hi g)]
  refine integral_mono_ae (hi _) ((hi f).add (hi g)) ?_
  filter_upwards [Lp.coeFn_add f g] with ω h
  rw [h, Pi.add_apply]
  exact abs_add_le _ _

omit [IsProbabilityMeasure μ] in
private theorem mass_zero : mass (0 : Lp ℝ 2 μ) = 0 := by
  simpa only [zero_smul, abs_zero, zero_mul] using mass_smul 0 (0 : Lp ℝ 2 μ)

private theorem mass_le (f : Lp ℝ 2 μ) : mass f ≤ ‖f‖ := by
  simp only [mass, ← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

private theorem extend (J : V →ₗ[ℝ] Lp ℝ 2 μ) (L : V →ₗ[ℝ] ℝ)
    (hC : 0 ≤ C) (hb : ∀ v, |L v| ≤ C * mass (J v)) :
    ∃ T : StrongDual ℝ (Lp ℝ 2 μ), (∀ v, T (J v) = L v) ∧
      ∀ f, |T f| ≤ C * mass f := by
  have hk : J.rangeRestrict.ker ≤ L.ker := by
    rw [LinearMap.ker_rangeRestrict]
    intro v hv
    have h := hb v
    rw [LinearMap.mem_ker.mp hv, mass_zero, mul_zero] at h
    exact LinearMap.mem_ker.mpr (abs_nonpos_iff.mp h)
  let F : J.range →ₗ[ℝ] ℝ :=
    LinearMap.liftOfSurjective J.surjective_rangeRestrict ⟨L, hk⟩
  have he (v : V) : F (J.rangeRestrict v) = L v :=
    LinearMap.equivOfSurjective_apply J.surjective_rangeRestrict hk
  have hF (u : J.range) : F u ≤ C * mass u.val := by
    obtain ⟨v, rfl⟩ := J.surjective_rangeRestrict u
    rw [he]
    exact (le_abs_self _).trans (hb v)
  obtain ⟨T, ht, hle⟩ := exists_extension_of_le_sublinear ⟨J.range, F⟩
    (fun f => C * mass f)
    (fun a ha f => by rw [mass_smul, abs_of_pos ha, mul_left_comm])
    (fun f g => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (mass_add f g) hC) hF
  have hbound (f : Lp ℝ 2 μ) : |T f| ≤ C * mass f := by
    have h := hle ((-1 : ℝ) • f)
    rw [mass_smul, abs_neg, abs_one, one_mul, neg_one_smul, map_neg] at h
    exact abs_le.mpr ⟨neg_le.mp h, hle f⟩
  refine ⟨T.mkContinuous C ?_, fun v => (ht (J.rangeRestrict v)).trans (he v), hbound⟩
  intro f
  rw [Real.norm_eq_abs]
  exact (hbound f).trans (mul_le_mul_of_nonneg_left (mass_le f) hC)

private theorem ae_bound (d : Lp ℝ 2 μ) (h : ∀ f, |⟪d, f⟫_ℝ| ≤ C * mass f) :
    ∀ᵐ ω ∂μ, |d ω| ≤ C := by
  have hset (s : Set Ω) (hs : MeasurableSet s) (hf : μ s < ∞) :
      |∫ ω in s, d ω ∂μ| ≤ μ.real s * C := by
    let g := indicatorConstLp 2 hs hf.ne (1 : ℝ)
    have hm : mass g = μ.real s := by
      have he : (fun ω => |g ω|) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [show ⇑g =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) from
          indicatorConstLp_coeFn] with ω hω
        by_cases hmem : ω ∈ s <;> simp [hω, hmem]
      rw [mass, integral_congr_ae he, integral_indicator hs, setIntegral_const,
        smul_eq_mul, mul_one]
    have hb := h g
    rw [real_inner_comm, hm, mul_comm C] at hb
    simpa only [g, L2.inner_indicatorConstLp_eq_setIntegral_inner, Real.inner_apply, one_mul]
      using hb
  have hi := (Lp.memLp d).integrable one_le_two
  have hu : ⇑d ≤ᵐ[μ] fun _ => C := by
    refine ae_le_of_forall_setIntegral_le hi (integrable_const C) fun s hs hf => ?_
    rw [setIntegral_const, smul_eq_mul]
    exact (abs_le.mp (hset s hs hf)).2
  have hl : (fun _ => -C) ≤ᵐ[μ] ⇑d := by
    refine ae_le_of_forall_setIntegral_le (integrable_const (-C)) hi fun s hs hf => ?_
    rw [setIntegral_const, smul_eq_mul, mul_neg]
    exact (abs_le.mp (hset s hs hf)).1
  filter_upwards [hu, hl] with ω hu' hl'
  exact abs_le.mpr ⟨hl', hu'⟩

/-- A reading dominated by the first moment on a family of square-integrable
tests is integration against a measurable density with the same pointwise bound. -/
theorem exists_density (J : V →ₗ[ℝ] Lp ℝ 2 μ) (L : V →ₗ[ℝ] ℝ) (hC : 0 ≤ C)
    (hb : ∀ v, |L v| ≤ C * ∫ ω, |J v ω| ∂μ) :
    ∃ d : Ω → ℝ, Measurable d ∧ (∀ ω, |d ω| ≤ C) ∧ ∀ v, L v = ∫ ω, d ω * J v ω ∂μ := by
  obtain ⟨T, ht, hbound⟩ := extend J L hC hb
  let y := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm T
  have he (f : Lp ℝ 2 μ) : ⟪y, f⟫_ℝ = T f := InnerProductSpace.toDual_symm_apply
  have hy := ae_bound (C := C) y (fun f => by rw [he]; exact hbound f)
  let d := fun ω => max (-C) (min C (y ω))
  have hd : d =ᵐ[μ] ⇑y := by
    filter_upwards [hy] with ω hω
    exact (congrArg (max (-C)) (min_eq_right (abs_le.mp hω).2)).trans
      (max_eq_right (abs_le.mp hω).1)
  refine ⟨d, measurable_const.max (measurable_const.min (Lp.stronglyMeasurable y).measurable),
    fun ω => abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hC) (min_le_left _ _)⟩, ?_⟩
  intro v
  rw [← ht, ← he, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hd] with ω hω
  rw [Real.inner_apply, hω]

/-- Version for a subspace of bounded measurable functions, prior to taking
equivalence classes modulo almost-everywhere equality. -/
theorem exists_density_of_bound (S : Submodule ℝ (Ω → ℝ)) (L : S →ₗ[ℝ] ℝ)
    (hS : ∀ v : S, Measurable v.val ∧ ∃ M : ℝ, ∀ ω, |v.val ω| ≤ M)
    (hC : 0 ≤ C) (hb : ∀ v : S, |L v| ≤ C * ∫ ω, |v.val ω| ∂μ) :
    ∃ d : Ω → ℝ, Measurable d ∧ (∀ ω, |d ω| ≤ C) ∧
      ∀ v : S, L v = ∫ ω, d ω * v.val ω ∂μ := by
  have hv (v : S) : MemLp v.val 2 μ := by
    obtain ⟨hm, M, hM⟩ := hS v
    exact MemLp.of_bound hm.aestronglyMeasurable M
      (.of_forall fun ω => (Real.norm_eq_abs _).le.trans (hM ω))
  let J : S →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v => (hv v).toLp v.val
      map_add' := fun v w => MemLp.toLp_add (hv v) (hv w)
      map_smul' := fun c v => MemLp.toLp_const_smul c (hv v) }
  have hj (v : S) : ⇑(J v) =ᵐ[μ] v.val := (hv v).coeFn_toLp
  have h (v : S) : |L v| ≤ C * ∫ ω, |J v ω| ∂μ := by
    exact (hb v).trans_eq (congrArg (C * ·) (integral_congr_ae ((hj v).symm.fun_comp abs)))
  obtain ⟨d, hm, hd, he⟩ := exists_density J L hC h
  refine ⟨d, hm, hd, fun v => (he v).trans (integral_congr_ae ?_)⟩
  filter_upwards [hj v] with ω hω
  rw [hω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.WallDensity
end
