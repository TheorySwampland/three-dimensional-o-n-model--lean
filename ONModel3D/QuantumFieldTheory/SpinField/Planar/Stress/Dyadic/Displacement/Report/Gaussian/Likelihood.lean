module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Time
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Translation
public import Mathlib.Data.Matrix.Mul

/-!
# White-noise likelihoods and the exact two-copy inner product
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

open Matrix

def likelihood (x z : Table I) := Real.exp (x ⬝ᵥ z - (x ⬝ᵥ x) / 2)

theorem likelihood_pos (x z : Table I) : 0 < likelihood x z :=
  Real.exp_pos _

theorem likelihood_continuous :
    Continuous (fun p : Table I × Table I => likelihood p.1 p.2) := by
  unfold likelihood dotProduct
  fun_prop

theorem likelihood_measurable (x : Table I) : Measurable (likelihood x) :=
  likelihood_continuous.measurable.comp (measurable_const.prodMk measurable_id)

theorem likelihood_shift (v : Table I) :
    (law I).map (fun z => z+v) =
      (law I).withDensity (fun z => ENNReal.ofReal (likelihood v z)) := by
  have hh := StatisticalMechanics.FixedCenter.Four.Innovation.step_shift
    (show (0:ℝ) < 1 by norm_num) v
  have he (z : Table I) :
      Real.exp (∑ i, (v i*z i - v i^2/2)/1) = likelihood v z := by
    simp only [likelihood,dotProduct,div_one,Finset.sum_sub_distrib,Finset.sum_div,sq]
  simp only [he, StatisticalMechanics.FixedCenter.Four.Mesh.step,Real.toNNReal_one] at hh
  exact hh

theorem likelihood_read (v : Table I) {q : Table I → ℝ} (hq : Measurable q) :
    (∫ z, likelihood v z * q z ∂law I) = smooth q v := by
  have he := integral_map (μ := law I) (measurable_id.add_const v).aemeasurable
    hq.aestronglyMeasurable
  change (∫ z, q z ∂(law I).map (fun x => x+v)) = _ at he
  rw [likelihood_shift,integral_withDensity_eq_integral_toReal_smul
    (likelihood_measurable v).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [ENNReal.toReal_ofReal (likelihood_pos _ _).le,smul_eq_mul,smooth,id_eq] using he

theorem likelihood_one (v : Table I) : (∫ z, likelihood v z ∂law I) = 1 := by
  simpa only [smooth,mul_one,integral_const,probReal_univ,one_smul] using
    likelihood_read v (measurable_const (a := (1:ℝ)))

theorem likelihood_integrable (v : Table I) : Integrable (likelihood v) (law I) :=
  Integrable.of_integral_ne_zero (by rw [likelihood_one]; norm_num)

theorem likelihood_pair (v w : Table I) (z : Table I) :
    likelihood v z * likelihood w z = Real.exp (v ⬝ᵥ w) * likelihood (v+w) z := by
  unfold likelihood
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [add_dotProduct,dotProduct_add,dotProduct_comm w v]
  ring

theorem likelihood_overlap (v w : Table I) :
    (∫ z, likelihood v z * likelihood w z ∂law I) = Real.exp (v ⬝ᵥ w) := by
  simp only [likelihood_pair,integral_const_mul,likelihood_one,mul_one]

theorem integrable_pair (v w : Table I) :
    Integrable (fun z => likelihood v z * likelihood w z) (law I) :=
  Integrable.of_integral_ne_zero (by rw [likelihood_overlap]; exact (Real.exp_pos _).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
