module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The one-site prior for the one-plus-two decomposition in
continuity/small.md and embedding/association/rank.md. A uniform height
on a diameter is recovered from its square and an independent fair sign.
The azimuthal direction has its own independent circle law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Critical.AxialComparison StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

def threeCoord (s : Spin 3) : (ℝ × ℝ) × (ℝ × ℝ) := ((s.val 0, 0), (s.val 1, s.val 2))

theorem continuous_threeCoord : Continuous threeCoord := by
  have hc (i : Fin (3 : ℕ+)) : Continuous (fun s : Spin 3 => s.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
  exact ((hc 0).prodMk continuous_const).prodMk ((hc 1).prodMk (hc 2))

def threeSquare (u : I) : I :=
  ⟨(1 - 2 * u.val)^2, sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr
    (abs_le.mpr (by constructor <;> linarith only [u.property.1, u.property.2]))⟩

theorem continuous_threeSquare : Continuous threeSquare :=
  ((continuous_const.sub (continuous_const.mul continuous_subtypeVal)).pow 2).subtype_mk _

def threePrior : Measure I := (volume : Measure I).map threeSquare

instance : IsProbabilityMeasure threePrior := by unfold threePrior; infer_instance

def threeSample (a : I × Bool × Circle) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (Real.sqrt a.1.val • (sign a.2.1, (0 : ℝ)),
    Real.sqrt (1 - a.1.val) • ((a.2.2 : ℂ).re, (a.2.2 : ℂ).im))

theorem continuous_threeSample : Continuous threeSample := by
  have hs : Continuous (fun b : Bool => (sign b, (0 : ℝ))) := continuous_of_discreteTopology
  have hu : Continuous (fun a : I × Bool × Circle => a.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hc : Continuous (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) :=
    (Complex.continuous_re.prodMk Complex.continuous_im).comp continuous_subtypeVal
  exact (hu.sqrt.smul (hs.comp (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_const.sub hu).sqrt.smul (hc.comp (continuous_snd.comp continuous_snd)))

private abbrev coin := uniformOn (Set.univ : Set Bool)

private theorem coin_map (e : Equiv.Perm Bool) : coin.map e = coin := by
  refine Measure.ext_of_singleton fun b => ?_
  have he : e ⁻¹' {b} = {e.symm b} := Set.ext fun _ => e.eq_symm_apply.symm
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _), he]
  simp only [coin, uniformOn_univ, Measure.count_singleton]

private def turn (b : Bool) (u : I) : I := if b then u else unitInterval.symm u

private theorem turn_preserving :
    MeasurePreserving (fun a : I × Bool => turn a.2 a.1) (volume.prod coin) volume := by
  have ht : MeasurePreserving (fun a : Bool × I => (a.1, turn a.1 a.2))
      (coin.prod volume) (coin.prod volume) := by
    refine (MeasurePreserving.id coin).skew_product (g := turn) ?_ ?_
    · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_snd (unitInterval.measurable_symm.comp measurable_snd)
    · refine Filter.Eventually.of_forall fun b => ?_
      cases b
      · exact unitInterval.measurePreserving_symm.map_eq
      · exact (MeasurePreserving.id volume).map_eq
  exact measurePreserving_snd.comp (ht.comp Measure.measurePreserving_swap)

private theorem measurable_adjustSign :
    Measurable (fun a : I × Bool => adjustSign (1 - 2 * a.1.val) a.2) := by
  have hm : Measurable fun a : I × Bool => 1 - 2 * a.1.val := by fun_prop
  have he : (fun a : I × Bool => adjustSign (1 - 2 * a.1.val) a.2) =
      (fun a => if 1 - 2 * a.1.val < 0 then Equiv.swap false true a.2 else a.2) := by
    funext a
    unfold adjustSign
    split <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_lt hm (measurable_const (a := (0 : ℝ))))
    ((measurable_of_countable (Equiv.swap false true)).comp measurable_snd) measurable_snd

private def signedHeight (a : I × Bool) : I :=
  turn (adjustSign (1 - 2 * a.1.val) a.2) a.1

private theorem signedHeight_preserving :
    MeasurePreserving signedHeight (volume.prod coin) volume := by
  have ht : MeasurePreserving (fun a : I × Bool =>
      (a.1, adjustSign (1 - 2 * a.1.val) a.2)) (volume.prod coin) (volume.prod coin) :=
    (MeasurePreserving.id (volume : Measure I)).skew_product
      (g := fun u b => adjustSign (1 - 2 * u.val) b) measurable_adjustSign
      (Filter.Eventually.of_forall fun _ => coin_map _)
  exact turn_preserving.comp ht

private theorem signedHeight_apply (u : I) (b : Bool) :
    1 - 2 * (signedHeight (u,b)).val = Real.sqrt (threeSquare u).val * sign b := by
  change _ = Real.sqrt ((1 - 2 * u.val)^2) * sign b
  rw [Real.sqrt_sq_eq_abs, adjustSign_apply]
  simp only [signedHeight, turn]
  cases adjustSign (1 - 2 * u.val) b <;> simp [sign, unitInterval.coe_symm_eq]
  ring

open Critical.Charge

private def poleIndex : Residual (N := 3) 1 2 := ⟨0, by decide⟩

private theorem distinct : (1 : Fin (3 : ℕ+)) ≠ 2 := by decide

private def sphereSample (a : I × Circle) : Spin 3 :=
  joinSpin distinct ((Three.axisChord poleIndex).point a.1, a.2)

private theorem sphereSample_preserving :
    MeasurePreserving sphereSample (volume.prod XY.uniform) (sphereLaw 3) := by
  let := Three.residual_subsingleton rfl distinct
  exact (joinSpin_preserving distinct).comp
    ((Three.axisChord_preserving poleIndex).prod (MeasurePreserving.id XY.uniform))

private theorem sphereSample_coord (u : I) (b : Bool) (z : Circle) :
    threeCoord (sphereSample (signedHeight (u,b),z)) = threeSample (threeSquare u,b,z) := by
  let := Three.residual_subsingleton rfl distinct
  let w := (Three.axisChord poleIndex).point (signedHeight (u,b))
  have h0 : w.val poleIndex = Real.sqrt (threeSquare u).val * sign b :=
    (Three.axisChord_point poleIndex _).trans (signedHeight_apply u b)
  have hsq : ‖w.val‖^2 = (threeSquare u).val := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single_of_mem poleIndex
      (Finset.mem_univ _) (fun i _ hi => (hi (Subsingleton.elim _ _)).elim), h0, mul_pow,
      Real.sq_sqrt (threeSquare u).property.1]
    cases b <;> simp [sign]
  have hr : discRadius w = Real.sqrt (1 - (threeSquare u).val) := by
    rw [discRadius, hsq]
  have h1 := congrArg Complex.re (coord_joinSpin distinct w z)
  have h2 := congrArg Complex.im (coord_joinSpin distinct w z)
  simp only [coord, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul,
    sub_zero, add_zero, zero_add, hr] at h1 h2
  change threeCoord (joinSpin distinct (w,z)) = _
  simp only [threeCoord, threeSample, Prod.smul_mk, smul_eq_mul, mul_zero, h1, h2,
    joinSpin_other distinct w z 0 (by decide) (by decide)]
  exact congrArg (fun t => ((t, (0 : ℝ)), _)) h0

theorem three_split :
    (sphereLaw 3).map threeCoord =
      (threePrior.prod ((uniformOn (Set.univ : Set Bool)).prod XY.uniform)).map (fun a =>
        (Real.sqrt a.1.val • (sign a.2.1, (0 : ℝ)),
          Real.sqrt (1 - a.1.val) • ((a.2.2 : ℂ).re, (a.2.2 : ℂ).im))) := by
  have hp := sphereSample_preserving.comp
    (signedHeight_preserving.prod (MeasurePreserving.id XY.uniform))
  have hq := (measurePreserving_prodAssoc threePrior coin XY.uniform).comp
    (((show MeasurePreserving threeSquare volume threePrior from
      ⟨continuous_threeSquare.measurable, rfl⟩).prod (MeasurePreserving.id coin)).prod
        (MeasurePreserving.id XY.uniform))
  change (sphereLaw 3).map threeCoord = (threePrior.prod (coin.prod XY.uniform)).map threeSample
  rw [← hp.map_eq, ← hq.map_eq, Measure.map_map continuous_threeCoord.measurable hp.measurable,
    Measure.map_map continuous_threeSample.measurable hq.measurable]
  apply congrArg (fun g : (I × Bool) × Circle → (ℝ × ℝ) × (ℝ × ℝ) =>
    ((volume.prod coin).prod XY.uniform).map g)
  funext p
  exact sphereSample_coord p.1.1 p.1.2 p.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
