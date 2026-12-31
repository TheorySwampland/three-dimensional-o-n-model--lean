module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Charge the cost at level zero and, for every failed level, the
square of the cost at the next level. This dominates the cost at the
first successful level even when the events are not nested. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℕ → Prop} {f b : ℕ → ℝ}

theorem cover (hf : 0 < f 0) (hm : ∀ n, MeasurableSet {σ | G σ n})
    (he : ∀ᵐ σ ∂μ, ∃ n, G σ n) (hs : Summable b)
    (hb : ∀ n, f (n+1)^2 * μ.real {σ | ¬ G σ n} ≤ b n) :
    ∃ D : Ω → ℝ, (∀ σ, 0 < D σ) ∧ Measurable D ∧
      Integrable (fun σ => D σ ^ 2) μ ∧
      (∫ σ, D σ ^ 2 ∂μ) ≤ f 0 ^ 2 + ∑' n, b n ∧
      ∀ᵐ σ ∂μ, ∃ n, G σ n ∧ f n ≤ D σ := by
  classical
  let B (n : ℕ) := {σ | ¬ G σ n}
  let Y (n : ℕ) := (B n).indicator (fun _ => ENNReal.ofReal (f (n+1) ^ 2))
  let U (σ : Ω) := ∑' n, Y n σ
  have hB (n : ℕ) : MeasurableSet (B n) := (hm n).compl
  have hY (n : ℕ) : Measurable (Y n) := measurable_const.indicator (hB n)
  have hU : Measurable U := Measurable.tsum hY
  have hbn (n : ℕ) : 0 ≤ b n :=
    (mul_nonneg (sq_nonneg _) measureReal_nonneg).trans (hb n)
  have hsum : (∫⁻ σ, U σ ∂μ) ≤ ENNReal.ofReal (∑' n, b n) := by
    unfold U
    rw [lintegral_tsum (fun n => (hY n).aemeasurable),ENNReal.ofReal_tsum_of_nonneg hbn hs]
    refine tsum_le_tsum fun n => ?_
    unfold Y
    rw [lintegral_indicator_const (hB n),← ofReal_measureReal (measure_ne_top μ (B n)),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hfin := hsum.trans_lt ENNReal.ofReal_lt_top
  have ht : ∀ᵐ σ ∂μ, U σ < ∞ := ae_lt_top hU hfin.ne
  have hi := integrable_toReal_of_lintegral_ne_top hU.aemeasurable hfin.ne
  let D (σ : Ω) := Real.sqrt (f 0 ^ 2 + (U σ).toReal)
  have hp (σ : Ω) : 0 < f 0 ^ 2 + (U σ).toReal :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hf) ENNReal.toReal_nonneg
  have hd (σ : Ω) : D σ ^ 2 = f 0 ^ 2 + (U σ).toReal := Real.sq_sqrt (hp σ).le
  refine ⟨D,fun σ => Real.sqrt_pos.mpr (hp σ),
    (measurable_const.add hU.ennreal_toReal).sqrt,?_,?_,?_⟩
  · simp only [hd]
    exact (integrable_const _).add hi
  · simp only [hd]
    rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
      integral_toReal hU.aemeasurable ht]
    exact add_le_add_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg hbn))) _
  filter_upwards [he,ht] with σ hex htop
  refine ⟨_,Nat.find_spec hex,Real.le_sqrt_of_sq_le ?_⟩
  cases h : Nat.find hex with
  | zero => exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  | succ n =>
    have hn : σ ∈ B n := Nat.find_min hex (show n < Nat.find hex by omega)
    have hle : ENNReal.ofReal (f (n+1)^2) ≤ U σ := by
      have hy : Y n σ ≤ U σ := le_tsum (fun j => Y j σ) n
      rwa [show Y n σ = _ from Set.indicator_of_mem hn _] at hy
    have hle' := ENNReal.toReal_mono htop.ne hle
    rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hle'
    exact hle'.trans (le_add_of_nonneg_left (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
