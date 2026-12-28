module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Evidence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Information
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Look
import Mathlib.Tactic.FieldSimp

/-! The excess log likelihood of the jointly reported measurements
is the Gaussian posterior information density at unit precisions.
The base table carries the true pins throughout the calculation. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Stress.Fixed.Construction.Posterior
open scoped ENNReal
variable {K L R I E : Type} [Fintype K] [Fintype L] [Fintype R] [Fintype I] [Fintype E]
    [DecidableEq I]
namespace Channel

variable (A : Channel I K) (B : Channel I L) (C : Channel I R)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

def extend (p : Data I K) (z : L → ℝ) : Data I (K ⊕ L) := (p.1,Sum.elim p.2 z)

theorem successive_density (p : Data I K) (z : L → ℝ) :
    Heat.density (A.family g S p).toMeasure (B.input S p.1) 1 z =
      (A.join B).evidence g S (extend p z) / A.evidence g S p := by
  change Heat.density (Heat.post (hidden g S p.1).toMeasure (A.input S p.1) 1 p.2)
    (B.input S p.1) 1 z = _
  rw [Joined.density_both _ (A.input_cont S p.1).measurable,← A.join_input, A.density_eq,
    (A.join B).density_eq,div_div_div_cancel_right₀ (fixed_pos g S p.1 1).ne']
  rfl

theorem scale_density (p : Data I K) (z : L → ℝ) :
    Heat.density (A.family g S p).toMeasure (B.input S p.1) 1 z =
      (A.join B).ratio g S (extend p z) * Heat.pdf 1 0 z / A.ratio g S p := by
  have hh : Heat.pdf 1 0 (Sum.elim p.2 z) = Heat.pdf 1 0 p.2 * Heat.pdf 1 0 z := by
    unfold Heat.pdf
    rw [Fintype.prod_sum_type]
    rfl
  have hp := A.evidence_pos g S p
  have hq := vacuum_pos g 1
  have hx := Heat.pdf_pos one_pos (0:K → ℝ) p.2
  have hy := Heat.pdf_pos one_pos (0:L → ℝ) z
  rw [A.successive_density,ratio,ratio]
  simp only [extend,hh]
  field_simp

theorem joint_integrable {F : Data I K → ℝ}
    (hf : Integrable F (A.joint g S).toMeasure) :
    Integrable (fun p => F p * A.evidence g S p) ((LeeYang.prior I 2).prod volume) := by
  change Integrable F (((LeeYang.prior I 2).prod volume).withDensity
    fun p => ENNReal.ofReal (A.evidence g S p / vacuum g 1)) at hf
  rw [integrable_withDensity_iff ((A.evidence_continuous g S).measurable.div_const _).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hf
  have he := hf.mul_const (vacuum g 1)
  refine he.congr (ae_of_all _ fun p => ?_)
  simp only [ENNReal.toReal_ofReal (div_pos (A.evidence_pos g S p) (vacuum_pos g 1)).le]
  have hp := vacuum_pos g 1
  field_simp

theorem extend_integral {F : Data I (K ⊕ L) → ℝ}
    (hf : Integrable F ((A.join B).joint g S).toMeasure) :
    (∫ w, F w ∂((A.join B).joint g S).toMeasure) =
      ∫ p, ∫ z, F (extend p z)
        ∂Heat.observed (A.family g S p).toMeasure (B.input S p.1) 1 ∂(A.joint g S).toMeasure := by
  let P := LeeYang.prior I 2
  let Q := volume (α := K → ℝ)
  let Z := volume (α := L → ℝ)
  let φ := fun p : Data I K × (L → ℝ) => extend p.1 p.2
  have hφ : MeasurePreserving φ ((P.prod Q).prod Z) (P.prod volume) := by
    have h := ((MeasurePreserving.id P).prod
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : K ⊕ L => ℝ))).comp
        (measurePreserving_prodAssoc P Q Z)
    convert h using 1
    funext p
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  let f := fun w => F w * (A.join B).evidence g S w
  have hi : Integrable f (P.prod volume) := (A.join B).joint_integrable g S hf
  have hj := hφ.integrable_comp_of_integrable hi
  have hz := integral_map hφ.aemeasurable
    ((show Integrable f ((P.prod Q).prod Z |>.map φ) by rw [hφ.map_eq]; exact hi).aestronglyMeasurable)
  rw [hφ.map_eq] at hz
  rw [(A.join B).integral_joint,A.integral_joint]
  apply congrArg (· / vacuum g 1)
  refine hz.trans ((integral_prod _ hj).trans ?_)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [Joined.output_integral _ (B.input_cont S p.1).measurable,← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [f,Function.comp_def,φ,A.successive_density,mul_assoc,div_mul_cancel₀ _
    (A.evidence_pos g S p).ne']

def difference (p : Data I (K ⊕ L ⊕ R)) :=
  (A.join (B.join C)).logRatio g S p + A.logRatio g S (p.1,p.2 ∘ Sum.inl)
    - (A.join B).logRatio g S (p.1,Sum.elim (p.2 ∘ Sum.inl) (p.2 ∘ Sum.inr ∘ Sum.inl))
    - (A.join C).logRatio g S (p.1,Sum.elim (p.2 ∘ Sum.inl) (p.2 ∘ Sum.inr ∘ Sum.inr))

theorem difference_pins : UsesPins S (A.difference B C g S) := by
  intro ξ η y
  unfold difference
  rw [(A.join (B.join C)).logRatio_pins g S ξ η, A.logRatio_pins g S ξ η,
    (A.join B).logRatio_pins g S ξ η,(A.join C).logRatio_pins g S ξ η]

theorem difference_meas : Measurable (A.difference B C g S) := by
  have h : Measurable fun p : Data I (K ⊕ L ⊕ R) => p.2 ∘ Sum.inl :=
    Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd
  have hv : Measurable fun p : Data I (K ⊕ L ⊕ R) => p.2 ∘ Sum.inr ∘ Sum.inl :=
    Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd
  have hw : Measurable fun p : Data I (K ⊕ L ⊕ R) => p.2 ∘ Sum.inr ∘ Sum.inr :=
    Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_snd
  exact ((((A.join (B.join C)).logRatio_meas g S).add
    ((A.logRatio_meas g S).comp (measurable_fst.prodMk h))).sub
      (((A.join B).logRatio_meas g S).comp
        (measurable_fst.prodMk (Joined.measurable_both h hv)))).sub
          (((A.join C).logRatio_meas g S).comp
            (measurable_fst.prodMk (Joined.measurable_both h hw)))

omit [Fintype I] [Fintype K] in
theorem scale_one (p : Data I K) :
    Precision.signal (Precision.scale (B.test S p) 1) = B.input S p.1 := by
  funext η i
  simp only [Precision.signal,Precision.scale,Real.sqrt_one,one_mul]
  rfl

omit [Fintype I] [Fintype K] in
theorem two_one (p : Data I K) :
    Precision.signal (Precision.two (B.test S p) (C.test S p) 1 1) = (B.join C).input S p.1 := by
  rw [B.join_input]
  funext η i
  cases i <;> simp only [Precision.signal,Precision.two,Precision.scale,Real.sqrt_one,one_mul,
    Joined.both,Sum.elim_inl,Sum.elim_inr] <;> rfl

theorem difference_eq (p : Data I K) (w : L ⊕ R → ℝ) :
    Precision.infoDensity (A.family g S p) (B.test S p) (C.test S p) 1 1 w =
      A.difference B C g S (extend p w) := by
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  have hn : Heat.pdf 1 0 w = Heat.pdf 1 0 x * Heat.pdf 1 0 y := by
    unfold Heat.pdf
    rw [Fintype.prod_sum_type]
    rfl
  have ha := A.ratio_pos g S p
  have hb := (A.join B).ratio_pos g S (extend p x)
  have hc := (A.join C).ratio_pos g S (extend p y)
  have hd := (A.join (B.join C)).ratio_pos g S (extend p w)
  have hx := Heat.pdf_pos one_pos (0:L → ℝ) x
  have hy := Heat.pdf_pos one_pos (0:R → ℝ) y
  rw [Precision.infoDensity, B.two_one, B.scale_one, C.scale_one,
    A.scale_density,A.scale_density,A.scale_density,hn]
  have he :
      ((A.join (B.join C)).ratio g S (extend p w) * (Heat.pdf 1 0 x * Heat.pdf 1 0 y) /
        A.ratio g S p) / (((A.join B).ratio g S (extend p x) * Heat.pdf 1 0 x / A.ratio g S p)
        * ((A.join C).ratio g S (extend p y) * Heat.pdf 1 0 y / A.ratio g S p)) =
      (A.join (B.join C)).ratio g S (extend p w) * A.ratio g S p /
        ((A.join B).ratio g S (extend p x) * (A.join C).ratio g S (extend p y)) := by
    field_simp
  rw [he,Real.log_div (mul_pos hd ha).ne' (mul_pos hb hc).ne',Real.log_mul hd.ne' ha.ne',
    Real.log_mul hb.ne' hc.ne',← sub_sub]
  rfl

theorem compute_info (hi : Integrable (A.difference B C g S)
    ((A.join (B.join C)).joint g S).toMeasure) :
    (∫ w, A.difference B C g S w ∂((A.join (B.join C)).joint g S).toMeasure) =
      A.info B C g S := by
  rw [A.extend_integral _ g S hi,info]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  have hm : Measurable (fun z : L ⊕ R → ℝ => extend p z) :=
    measurable_const.prodMk (Joined.measurable_both measurable_const measurable_id)
  have ht := Heat.measurable_read ((B.join C).input_cont S p.1).measurable 1
  have hs : Measurable (fun z : L ⊕ R → ℝ => A.difference B C g S (extend p z)) :=
    (A.difference_meas B C g S).comp hm
  dsimp only
  rw [Heat.observed,integral_map ht.aemeasurable hs.aestronglyMeasurable,Precision.information]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [A.difference_eq,Precision.report,B.two_one]

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
