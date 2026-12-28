module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import UniqueCFT.Field.MomentDeterminationBound

/-! Annihilating all powers of linear projections of an observation
annihilates every square-integrable Borel reading. The two parts of
the orthogonal vector give finite tilted laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open MeasureTheory Filter
open scoped Topology InnerProductSpace

variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {X : Ω → E} {u : Ω → ℝ}

private def tilt (P : Measure Ω) (u : Ω → ℝ) :=
  P.withDensity (fun ω => ENNReal.ofReal (u ω))

private theorem tilt_integral (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω) (f : Ω → ℝ) :
    (∫ ω, f ω ∂tilt P u) = ∫ ω, u ω * f ω ∂P := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hu.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

private theorem tilt_integrable (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω)
    (hp : MemLp u 2 P) {f : Ω → ℝ} (hf : MemLp f 2 P) : Integrable f (tilt P u) := by
  rw [tilt, integrable_withDensity_iff hu.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _)]
  exact hf.integrable_mul hp

private theorem tilt_finite [IsFiniteMeasure P] (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω)
    (hp : MemLp u 2 P) : IsFiniteMeasure (tilt P u) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    (tilt_integrable hu hn hp (memLp_const _))

private theorem tilt_series (hu : Measurable u) (hn : ∀ ω, 0 ≤ u ω)
    (hp : MemLp u 2 P) (hx : Measurable X) (L : StrongDual ℝ E)
    (he : MemLp (fun ω => Real.exp |L (X ω)|) 2 P) :
    HasSum (fun n : ℕ => (∫ ω, u ω * L (X ω) ^ n ∂P : ℝ) *
        Complex.I ^ n / (n.factorial : ℂ))
      (charFunDual ((tilt P u).map X) L) := by
  rw [charFunDual_apply, integral_map hx.aemeasurable (by fun_prop)]
  have hs := UniqueCFT.hasSum_characteristic_of_integrable_exp_abs
    (L.continuous.measurable.comp hx) (tilt_integrable hu hn hp he)
  exact hs.congr_fun fun n => by rw [tilt_integral hu hn]; rfl

private theorem tilt_diff (hu : Measurable u) (hp : MemLp u 2 P)
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, f ω ∂tilt P (fun ω => max (u ω) 0)) -
      (∫ ω, f ω ∂tilt P (fun ω => max (-u ω) 0)) =
        ∫ ω, u ω * f ω ∂P := by
  rw [tilt_integral (hu.max measurable_const) (fun _ => le_max_right ..),
    tilt_integral (show Measurable (fun ω => max (-u ω) 0) from hu.neg.max measurable_const) (fun _ => le_max_right ..),
    ← integral_sub (show Integrable (fun ω => max (u ω) 0 * f ω) P from hp.pos_part.integrable_mul hf)
      (show Integrable (fun ω => max (-u ω) 0 * f ω) P from hp.neg_part.integrable_mul hf)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change max (u ω) 0 * f ω - max (-u ω) 0 * f ω = u ω * f ω
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]

/-- Orthogonality to all scalar powers suffices even for a discontinuous
Borel readout. The exponential hypothesis is required only on projections. -/
theorem integral_mul_eq_zero [SecondCountableTopology E] [CompleteSpace E]
    [IsFiniteMeasure P] (hu : Measurable u) (hp : MemLp u 2 P)
    (hx : Measurable X) (he : ∀ L : StrongDual ℝ E, MemLp (fun ω => Real.exp |L (X ω)|) 2 P)
    (hm : ∀ (L : StrongDual ℝ E) (n : ℕ), MemLp (fun ω => L (X ω)^n) 2 P)
    (hz : ∀ (L : StrongDual ℝ E) (n : ℕ), (∫ ω, u ω * L (X ω)^n ∂P) = 0)
    {F : E → ℝ} (hF : Measurable F) (hf : MemLp (fun ω => F (X ω)) 2 P) :
    (∫ ω, u ω * F (X ω) ∂P) = 0 := by
  let A := tilt P (fun ω => max (u ω) 0)
  let B := tilt P (fun ω => max (-u ω) 0)
  have : IsFiniteMeasure A := tilt_finite (hu.max measurable_const)
    (fun _ => le_max_right ..) hp.pos_part
  have : IsFiniteMeasure B := tilt_finite (show Measurable (fun ω => max (-u ω) 0) from hu.neg.max measurable_const)
    (fun _ => le_max_right ..) hp.neg_part
  have h : A.map X = B.map X := by
    apply Measure.ext_of_charFunDual
    funext L
    have ha := tilt_series (hu.max measurable_const) (fun _ => le_max_right ..)
      hp.pos_part hx L (he L)
    have hb := tilt_series (show Measurable (fun ω => max (-u ω) 0) from hu.neg.max measurable_const) (fun _ => le_max_right ..)
      hp.neg_part hx L (he L)
    refine ha.unique (hb.congr_fun fun n => ?_)
    have ht := sub_eq_zero.mp ((tilt_diff hu hp (hm L n)).trans (hz L n))
    rw [tilt_integral (hu.max measurable_const) (fun _ => le_max_right ..),
      tilt_integral (show Measurable (fun ω => max (-u ω) 0) from hu.neg.max measurable_const) (fun _ => le_max_right ..)] at ht
    rw [ht]
  have hh := congrArg (fun Q => ∫ y, F y ∂Q) h
  change (∫ y, F y ∂A.map X) = ∫ y, F y ∂B.map X at hh
  rw [integral_map hx.aemeasurable hF.aestronglyMeasurable,
    integral_map hx.aemeasurable hF.aestronglyMeasurable] at hh
  exact (tilt_diff hu hp hf).symm.trans (sub_eq_zero.mpr hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
