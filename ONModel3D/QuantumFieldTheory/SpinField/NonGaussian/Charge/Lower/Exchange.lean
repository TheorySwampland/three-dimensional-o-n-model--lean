module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Bound.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Fusion.Expansion

/-! Sum the six-label exchange with both magnetic legs in one box.
The inequalities are off-diagonal in the harmonic labels only when
that restriction is later imposed by the choice of subboxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def row (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x : Site) : ℝ :=
  ∑ i ∈ box R, twoPoint ν (i-x)

def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x y : Site) : ℝ :=
  ∑ i ∈ box R, ∑ j ∈ box R, Bridge.deficit ν x i y j

def leg (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x y : Site) : ℝ :=
  ∑ i ∈ box R, Bridge.fourPoint ν x x y i

theorem row_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x : Site) :
    0 ≤ row ν R x := Finset.sum_nonneg fun _ _ => Threshold.twoPoint_nonneg hν _

theorem cost_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    0 ≤ cost ν R x y := by
  rw [free_unique hν Threshold.free_at_chi]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Bridge.deficit_nonneg Threshold.betaChi_pos.le _ _ _ _

theorem leg_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    0 ≤ leg ν R x y := by
  apply Finset.sum_nonneg
  intro i _
  rw [Bridge.fourPoint_swap]
  exact Encounter.point_fusion_nonneg hν _ _ _

theorem kernel_eq_corr (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    kernel ν (x-y) =
      Dipole.corr ν (XY.evaluation x ^ 2 / XY.evaluation y ^ 2) := by
  rw [← integral_kernel hν]
  apply integral_congr_ae
  filter_upwards with σ
  rw [div_pow]
  rfl

theorem exchange (hν : IsFreeBoundaryState betaChi ν) (x y i j : Site) :
    kernel ν (x-y) * Bridge.fourPoint ν x i y j ≤
      twoPoint ν (x-y) * Dipole.mixed ν x y i j +
        Bridge.fourPoint ν x x y j * Bridge.fourPoint ν y y x i := by
  have he : Bridge.fourPoint ν x i y j =
      ∫ σ, XY.re (XY.point (σ x) / XY.point (σ y) * (XY.point (σ i) / XY.point (σ j)))
        ∂ν.toMeasure := by
    simp only [Bridge.fourPoint, div_mul_div_comm]
  rw [he, kernel_eq_corr hν, ← Dipole.corr_dipole hν, free_unique hν Threshold.free_at_chi]
  simp only [Bridge.fourPoint,← sq]
  exact Bridge.freeState_six_le Threshold.betaChi_pos.le x y i j

theorem mixed_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x y : Site) :
    mixed ν R x y = weight ν R ^ 2 *
      ∑ i ∈ box R, ∑ j ∈ box R, Dipole.mixed ν x y i j := by
  let z (i : Site) (σ : SpinConfiguration 2) := XY.point (σ i)
  let A (σ) := z x σ ^ 2 / z y σ ^ 2
  let T (i j : Site) (σ) := XY.re (A σ * (z i σ / z j σ))
  have hz (i) : Continuous (z i) := XY.point.continuous.comp (continuous_apply i)
  have hA : Continuous A := ((hz x).pow 2).div' ((hz y).pow 2)
  have hi (i j) : Integrable (T i j) ν.toMeasure :=
    (XY.continuous_re.comp (hA.mul ((hz i).div' (hz j)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ) : ‖total R σ‖^2 * XY.re (A σ) = ∑ i ∈ box R, ∑ j ∈ box R, T i j σ := by
    have hh : ‖total R σ‖^2 * XY.re (A σ) =
        ((A σ : ℂ) * (total R σ * conj (total R σ))).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
      rfl
    rw [hh, total, map_sum, Finset.sum_mul_sum]
    simp only [Finset.mul_sum,Complex.re_sum,T,XY.re,z,div_eq_mul_inv,
      Circle.coe_mul,Circle.coe_inv_eq_conj]
  have hs : (∫ σ, ‖total R σ‖^2 * XY.re (A σ) ∂ν.toMeasure) =
      ∑ i ∈ box R, ∑ j ∈ box R, Dipole.mixed ν x y i j := by
    simp only [he]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hi i j)]
    rfl
  rw [← hs]
  simp only [mixed,window,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_assoc,integral_const_mul,A,z,div_pow]

theorem kernel_le_mixed (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (x y : Site) :
    kernel ν (x-y) ≤ mixed ν R x y := by
  have h (i j : Site) :
      2 * kernel ν (x-y) * spinTwoPoint ν (j-i) ≤
        Dipole.mixed ν x y i j + Dipole.mixed ν x y j i := by
    rw [spinTwoPoint_neg (Threshold.state_of_free hν).stationary (j-i) |>.symm, neg_sub]
    change 2 * kernel ν (x-y) * twoPoint ν (i-j) ≤ _
    rw [kernel_eq_corr hν, ← Dipole.corr_dipole hν]
    have hh := Dipole.corr_ginibre hν (XY.evaluation x ^ 2 / XY.evaluation y ^ 2)
      (XY.evaluation i / XY.evaluation j)
    rw [div_eq_mul_inv _ (XY.evaluation i / XY.evaluation j),inv_div] at hh
    exact hh
  have hs := Finset.sum_le_sum (s := box R) (fun i _ =>
    Finset.sum_le_sum (s := box R) (fun j _ => h i j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← variance_eq_sum hν] at hs
  rw [Finset.sum_comm (s := box R) (t := box R) (f := fun i j => Dipole.mixed ν x y j i)] at hs
  rw [mixed_sum,weight_sq hν,le_inv_mul_iff₀ (variance_pos hν _)]
  linarith only [hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Lower
end
