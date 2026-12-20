module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAmplitude
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The planar prior in continuity/small.md, lines 25, 35 and 66.
The one-site version of Critical.PlanarAverage keeps the multiplicities
of the two independent signs at the endpoints of the amplitude interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Critical.AxialComparison StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

def twoCoord (s : Spin 2) : (ℝ × ℝ) × (ℝ × ℝ) := ((s.val 0, 0), (s.val 1, 0))

theorem continuous_twoCoord : Continuous twoCoord := by
  have hc (i : Fin (2 : ℕ+)) : Continuous (fun s : Spin 2 => s.val i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
  exact ((hc 0).prodMk continuous_const).prodMk ((hc 1).prodMk continuous_const)

def twoSample (a : I × Bool × Bool) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (Real.sqrt a.1.val • (sign a.2.1, (0 : ℝ)),
    Real.sqrt (1 - a.1.val) • (sign a.2.2, (0 : ℝ)))

theorem twoSample_apply (a : I × Bool × Bool) :
    twoSample a = (Real.sqrt a.1.val • (sign a.2.1, (0 : ℝ)),
      Real.sqrt (1 - a.1.val) • (sign a.2.2, (0 : ℝ))) := rfl

theorem continuous_twoSample : Continuous twoSample := by
  have hs : Continuous (fun b : Bool => (sign b, (0 : ℝ))) := continuous_of_discreteTopology
  have hu : Continuous (fun a : I × Bool × Bool => a.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  exact (hu.sqrt.smul (hs.comp (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_const.sub hu).sqrt.smul (hs.comp (continuous_snd.comp continuous_snd)))

private theorem two_orbit_sum (F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (s : Spin 2) :
    (∑ b : Bool, ∑ c : Bool, F (twoSample (squaredAmplitude s, b, c))) =
      ∑ b : Bool, ∑ c : Bool, F (twoCoord (rotateSpin (planarSigns b c) s)) := by
  refine Fintype.sum_equiv (adjustSign (s.val 0)) _ _ fun b =>
    Fintype.sum_equiv (adjustSign (s.val 1)) _ _ fun c => congrArg F ?_
  have he : 1 - (squaredAmplitude s).val = s.val 1 ^ 2 := by
    change 1 - s.val 0 ^ 2 = _
    linarith only [planar_squares s]
  have h₁ : Real.sqrt (squaredAmplitude s).val = |s.val 0| := Real.sqrt_sq_eq_abs _
  simp only [twoSample, twoCoord, Prod.smul_mk, smul_eq_mul, mul_zero,
    planarSigns_first, planarSigns_second, h₁, he, Real.sqrt_sq_eq_abs, adjustSign_apply]

private theorem integral_bool_pair (F : Bool × Bool → ℝ) :
    (∫ p, F p ∂(uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))) =
      (1/4 : ℝ) * ∑ b : Bool, ∑ c : Bool, F (b, c) := by
  have hc : Continuous F := continuous_of_discreteTopology
  rw [integral_fintype (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul, measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

theorem two_split :
    (sphereLaw 2).map twoCoord =
      (amplitudePrior.prod ((uniformOn (Set.univ : Set Bool)).prod
        (uniformOn (Set.univ : Set Bool)))).map (fun a =>
          (Real.sqrt a.1.val • (sign a.2.1, (0 : ℝ)),
            Real.sqrt (1 - a.1.val) • (sign a.2.2, (0 : ℝ)))) := by
  let m := (uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool))
  change (sphereLaw 2).map twoCoord = (amplitudePrior.prod m).map twoSample
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hi : Integrable (fun a => F (twoSample a)) (amplitudePrior.prod m) :=
    (F.continuous.comp continuous_twoSample).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_map continuous_twoCoord.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map continuous_twoSample.aemeasurable F.continuous.aestronglyMeasurable,
    integral_prod _ hi]
  have hb (u : I) : (∫ p, F (twoSample (u, p)) ∂m) =
      (1/4 : ℝ) * ∑ b : Bool, ∑ c : Bool, F (twoSample (u, b, c)) :=
    integral_bool_pair (fun p => F (twoSample (u, p)))
  have hc : Continuous (fun u : I => ∑ b : Bool, ∑ c : Bool, F (twoSample (u, b, c))) :=
    continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
      F.continuous.comp (continuous_twoSample.comp (continuous_id.prodMk continuous_const))
  simp_rw [hb]
  rw [integral_const_mul, amplitudePrior, integral_map continuous_squaredAmplitude.aemeasurable
    hc.aestronglyMeasurable]
  simp_rw [two_orbit_sum]
  have hi' (b c : Bool) : Integrable
      (fun s => F (twoCoord (rotateSpin (planarSigns b c) s))) (sphereLaw 2) :=
    ((F.continuous.comp continuous_twoCoord).comp (rotateSpin (planarSigns b c)).continuous
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (b c : Bool) :
      (∫ s, F (twoCoord (rotateSpin (planarSigns b c) s)) ∂sphereLaw 2) =
        ∫ s, F (twoCoord s) ∂sphereLaw 2 :=
    (rotateSpin_measurePreserving (planarSigns b c)).integral_comp
      (rotateSpin (planarSigns b c)).measurableEmbedding (fun s => F (twoCoord s))
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hi' b c]
  simp only [integral_finsetSum _ (fun c _ => hi' _ c), he]
  simp only [Fintype.sum_bool]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
