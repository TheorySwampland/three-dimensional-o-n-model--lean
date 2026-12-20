module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! Differentiate a rotation-invariant complex moment twice at zero.
Compactness gives the uniform bounds needed to differentiate each integral. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

private theorem integral_deriv_zero (A B : ℝ → Ω → ℂ) (ha : Continuous A.uncurry)
    (hb : Continuous B.uncurry) (hd : ∀ t ω, HasDerivAt (fun r => A r ω) (B t ω) t)
    {c : ℂ} (h : ∀ t, (∫ ω, A t ω ∂μ) = c) (t : ℝ) : (∫ ω, B t ω ∂μ) = 0 := by
  have hc := (isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_univ (X := Ω))
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
  have hA (r) : Continuous (A r) := ha.comp (continuous_const.prodMk continuous_id)
  have hB : Continuous (B t) := hb.comp (continuous_const.prodMk continuous_id)
  have ht := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := A) (F' := B)
    (x₀ := t) (s := Set.Icc (t - 1) (t + 1)) (bound := fun _ => M)
    (Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one _))
    (Eventually.of_forall fun r => (hA r).aestronglyMeasurable)
    ((hA t).integrable_of_hasCompactSupport (.of_compactSpace _)) hB.aestronglyMeasurable
    (Eventually.of_forall fun ω r hr => hM (r,ω) ⟨hr,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun ω r _ => hd r ω)).2
  exact ht.unique ((hasDerivAt_const t c).congr_of_eventuallyEq (Eventually.of_forall h))

theorem angular_moment_recurrence {X Y : Ω → ℂ} (hX : Continuous X) (hY : Continuous Y)
    (n : ℕ) (h : ∀ t : ℝ,
      (∫ ω, ((Real.cos t : ℂ) * X ω + (Real.sin t : ℂ) * Y ω)^(n+2) ∂μ) =
      ∫ ω, (X ω)^(n+2) ∂μ) :
    (↑n + 1 : ℂ) * (∫ ω, (X ω)^n * (Y ω)^2 ∂μ) = ∫ ω, (X ω)^(n+2) ∂μ := by
  let Z (t : ℝ) (ω : Ω) := (Real.cos t : ℂ) * X ω + (Real.sin t : ℂ) * Y ω
  let W (t : ℝ) (ω : Ω) := ((-Real.sin t : ℝ) : ℂ) * X ω + (Real.cos t : ℂ) * Y ω
  have hZ : Continuous Z.uncurry :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
      (hX.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).mul
          (hY.comp continuous_snd))
  have hW : Continuous W.uncurry :=
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst).neg).mul
      (hX.comp continuous_snd)).add
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst)).mul
          (hY.comp continuous_snd))
  have hdZ (t ω) : HasDerivAt (fun r => Z r ω) (W t ω) t :=
    ((Real.hasDerivAt_cos t).ofReal_comp.mul_const (X ω)).add
      ((Real.hasDerivAt_sin t).ofReal_comp.mul_const (Y ω))
  have hdW (t ω) : HasDerivAt (fun r => W r ω) (-Z t ω) t := by
    convert ((Real.hasDerivAt_sin t).neg.ofReal_comp.mul_const (X ω)).add
      ((Real.hasDerivAt_cos t).ofReal_comp.mul_const (Y ω)) using 1
    simp only [Z, Complex.ofReal_neg, neg_mul, neg_add]
  let B (t : ℝ) (ω : Ω) := Z t ω ^ (n+1) * W t ω
  have hb : Continuous B.uncurry := (hZ.pow _).mul hW
  have hb0 (t : ℝ) : (∫ ω, B t ω ∂μ) = 0 := by
    have he := integral_deriv_zero μ (fun r ω => Z r ω ^ (n+2))
      (fun r ω => ((n+2 : ℕ) : ℂ) * B r ω) (hZ.pow _) (continuous_const.mul hb)
      (fun r ω => by simpa only [B, mul_assoc] using! (hdZ r ω).fun_pow (n+2)) h t
    rw [integral_const_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (by omega : n+2 ≠ 0))
  let C (t : ℝ) (ω : Ω) := (↑n + 1 : ℂ) * (Z t ω ^ n * W t ω ^ 2) - Z t ω ^ (n+2)
  have hc : Continuous C.uncurry :=
    (continuous_const.mul ((hZ.pow n).mul (hW.pow 2))).sub (hZ.pow (n+2))
  have hdB (t ω) : HasDerivAt (fun r => B r ω) (C t ω) t := by
    convert ((hdZ t ω).fun_pow (n+1)).mul (hdW t ω) using 1
    simp only [C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hz := integral_deriv_zero μ B C hb hc hdB hb0 0
  simp only [C, Z, W, Real.cos_zero, Real.sin_zero, neg_zero, Complex.ofReal_one,
    Complex.ofReal_zero, one_mul, zero_mul, add_zero, zero_add] at hz
  have hxy : Integrable (fun ω => (X ω)^n * (Y ω)^2) μ :=
    ((hX.pow n).mul (hY.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hx : Integrable (fun ω => (X ω)^(n+2)) μ :=
    (hX.pow (n+2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rwa [integral_sub (hxy.const_mul _) hx, integral_const_mul, sub_eq_zero] at hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
