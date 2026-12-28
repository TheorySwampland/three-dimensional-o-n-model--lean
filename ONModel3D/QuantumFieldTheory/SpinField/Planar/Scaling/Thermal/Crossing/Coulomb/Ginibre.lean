module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Sign
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Derivative
import Mathlib.Probability.Moments.Covariance

/-! The product of two real components is an average of two cosine
characters. Ginibre positivity for each pair of characters gives
the lower bound on the four-point function in any pairing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb

open Critical NonGaussian MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Large.Plane (re_point)
open StatisticalMechanics.FixedCenter.Large.Diagonal (re_mul_re)
open Bridge.Arm (readCharge freeState_ginibre)

variable {β : ℝ}

private noncomputable def cosine (p : XY.Charge Site) (σ : SpinConfiguration 2) : ℝ :=
  XY.re (p fun x => XY.point (σ x))

private theorem continuous_cosine (p : XY.Charge Site) : Continuous (cosine p) :=
  XY.continuous_re.comp ((map_continuous p).comp
    (continuous_pi fun x => XY.point.continuous.comp (continuous_apply x)))

private theorem cos_lp (β : ℝ) (p : XY.Charge Site) :
    MemLp (cosine p) 2 (XY.freeState β).toMeasure :=
  (continuous_cosine p).memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem cos_covariance (hb : 0 ≤ β) (p q : XY.Charge Site) :
    0 ≤ covariance (cosine p) (cosine q) (XY.freeState β).toMeasure := by
  have he (σ) : cosine p σ * cosine q σ =
      1/2 * (cosine (p*q) σ + cosine (p/q) σ) :=
    re_mul_re _ _
  rw [covariance_eq_sub (cos_lp β p) (cos_lp β q)]
  change 0 ≤ (∫ σ, cosine p σ * cosine q σ ∂(XY.freeState β).toMeasure) -
    readCharge (XY.freeState β) p * readCharge (XY.freeState β) q
  simp_rw [he]
  rw [integral_const_mul,integral_add ((continuous_cosine _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((continuous_cosine _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  change 0 ≤ 1/2 * (readCharge (XY.freeState β) (p*q) + readCharge (XY.freeState β) (p/q)) -
    readCharge (XY.freeState β) p * readCharge (XY.freeState β) q
  linarith only [freeState_ginibre hb (Dipole.local_charge p) (Dipole.local_charge q)]

private noncomputable def product (x y : Site) (σ : SpinConfiguration 2) : ℝ :=
  (σ x).val 0 * (σ y).val 0

private theorem product_eq (x y : Site) :
    product x y = fun σ => 1/2 * ((cosine (XY.evaluation x * XY.evaluation y) +
      cosine (XY.evaluation x / XY.evaluation y)) σ) := by
  funext σ
  rw [product,← re_point,← re_point,re_mul_re]
  rfl

private theorem product_lp (β : ℝ) (x y : Site) :
    MemLp (product x y) 2 (XY.freeState β).toMeasure := by
  rw [product_eq]
  exact ((cos_lp β _).add (cos_lp β _)).const_mul _

theorem pair_lower (hb : 0 ≤ β) (a b c d : Site) :
    spinMoment (XY.freeState β) (fun _ : Fin 2 => 0) ![a,b] *
      spinMoment (XY.freeState β) (fun _ : Fin 2 => 0) ![c,d] ≤
        spinMoment (XY.freeState β) (fun _ : Fin 4 => 0) ![a,b,c,d] := by
  have h : 0 ≤ covariance (product a b) (product c d) (XY.freeState β).toMeasure := by
    rw [product_eq,product_eq,covariance_const_mul_left,covariance_const_mul_right,
      covariance_add_left (cos_lp β _) (cos_lp β _) ((cos_lp β _).add (cos_lp β _)),
      covariance_add_right (cos_lp β _) (cos_lp β _) (cos_lp β _),
      covariance_add_right (cos_lp β _) (cos_lp β _) (cos_lp β _)]
    have hp : 0 < (1:ℝ)/2 := by norm_num
    exact mul_nonneg hp.le (mul_nonneg hp.le (add_nonneg
      (add_nonneg (cos_covariance hb _ _) (cos_covariance hb _ _))
      (add_nonneg (cos_covariance hb _ _) (cos_covariance hb _ _))))
  rw [covariance_eq_sub (product_lp β a b) (product_lp β c d),sub_nonneg] at h
  simpa [spinMoment,Fin.prod_univ_two,Fin.prod_univ_four,product,mul_assoc] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Coulomb
