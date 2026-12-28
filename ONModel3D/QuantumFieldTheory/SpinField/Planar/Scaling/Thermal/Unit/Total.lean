module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.CenterPlane.Cubic

/-! Thermal variance for the uniform perturbation in all three directions.
The pressure energy counts each outgoing edge exactly once. Cubic symmetry
identifies the three diagonal terms and Ginibre controls the mixed signs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit

open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Pressure (energy core)
open Quenched (permSite permSiteEquiv)
open NonGaussian (betaChi)
open QFTInfra.LatticeMaximalCorrelation (signedPermutation)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private noncomputable def parallel (R : ℕ) (i : Fin 3) : C(SpinConfiguration 2, ℝ) :=
  ∑ x ∈ box R, bondValue 2 (x,i)

private theorem parallel_eq (R : ℕ) (i : Fin 3) (σ : SpinConfiguration 2) :
    parallel R i σ = ∑ x ∈ box R, bondValue 2 (x,i) σ := by
  simp only [parallel, ContinuousMap.sum_apply]

private theorem parallel_variance (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (i : Fin 3) :
    variance (parallel R i) ν.toMeasure = boxVariance ν R := by
  let e := Equiv.swap (0 : Fin 3) i
  have he : signedPermutation e.symm 1 = permSite e := by
    funext x j
    simp [signedPermutation, Quenched.permSite]
  have hc := (NonGaussian.Threshold.reflected hν).1.cubic e.symm 1 (fun _ => .inl rfl)
  rw [he] at hc
  have hp (σ : SpinConfiguration 2) : parallel R 0 (σ ∘ permSite e) = parallel R i σ := by
    rw [parallel_eq, parallel_eq]
    refine Finset.sum_equiv (permSiteEquiv e) (fun x => ?_) (fun x _ => ?_)
    · rw [Quenched.permSiteEquiv_apply, ← CenterPlane.permRegion_box e R, Quenched.mem_permRegion]
      rw [CenterPlane.permRegion_box]
    · simp only [bondValue_apply, Function.comp_apply, Quenched.permSiteEquiv_apply,
        target, Quenched.permSite_add, Quenched.permSite_step, e, Equiv.swap_apply_left]
  have hv := hc.variance_fun_comp (parallel R 0).continuous.measurable.aemeasurable
  simp only [hp] at hv
  rw [hv, boxVariance_eq, show (⇑(parallel R 0)) =
    (fun σ => ∑ x ∈ box R, bondValue 2 (x,0) σ) by funext σ; exact parallel_eq _ _ _]
  exact variance_fun_sum' (fun x _ => (bond_local ν x).memLp)

private theorem mixed_nonneg (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (i j : Fin 3) :
    0 ≤ covariance (parallel R i) (parallel R j) ν.toMeasure := by
  have he (k : Fin 3) : ⇑(parallel R k) = (fun σ => ∑ x ∈ box R, bondValue 2 (x,k) σ) :=
    funext (parallel_eq R k)
  have hi (x : Site) (k : Fin 3) : MemLp (bondValue 2 (x,k)) 2 ν.toMeasure :=
    (bondValue 2 (x,k)).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [he, he, covariance_fun_sum_fun_sum' (fun x _ => hi x i) (fun x _ => hi x j)]
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    bond_covariance_nonneg hν (x,i) (y,j)

theorem energy_variance_bound (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) :
    3 * boxVariance ν R ≤ variance (energy 2 (core R)) ν.toMeasure ∧
      variance (energy 2 (core R)) ν.toMeasure ≤ 9 * boxVariance ν R := by
  have he : ⇑(energy 2 (core R)) = (fun σ => ∑ i, parallel R i σ) := by
    funext σ
    simp only [Pressure.energy_apply, core, Finset.sum_product, parallel_eq]
    rw [Finset.sum_comm]
  have hi (i : Fin 3) : MemLp (parallel R i) 2 ν.toMeasure :=
    (parallel R i).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hl (i : Fin 3) : boxVariance ν R ≤ ∑ j, covariance (parallel R i) (parallel R j)
      ν.toMeasure := by
    rw [← parallel_variance hν R i, ← covariance_self (hi i).aemeasurable]
    exact Finset.single_le_sum (fun j _ => mixed_nonneg hν R i j) (Finset.mem_univ i)
  have hu (i j : Fin 3) : covariance (parallel R i) (parallel R j) ν.toMeasure ≤
      boxVariance ν R := by
    have h := QFTInfra.LatticeMaximalCorrelation.covariance_sq_le (hi i) (hi j)
    rw [parallel_variance hν, parallel_variance hν, ← sq] at h
    exact le_of_sq_le_sq h (variance_nonneg _ _)
  rw [he, variance_fun_sum hi]
  constructor
  · simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  · refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu i j))).trans_eq ?_
    simp [nsmul_eq_mul]
    ring

theorem energy_variance_power (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α c C : ℝ, 0 < α ∧ α < 1 ∧ 0 < c ∧ 0 < C ∧ ∀ R : ℕ,
      c * ((R : ℝ)+1)^3 ≤ variance (energy 2 (core R)) ν.toMeasure ∧
      variance (energy 2 (core R)) ν.toMeasure ≤ C * ((R : ℝ)+1)^(4-α) := by
  obtain ⟨α,c,C,ha,hb,hc,hC,h⟩ := boxVariance_power hν
  refine ⟨α,3*c,9*C,ha,hb,by positivity,by positivity,fun R => ?_⟩
  obtain ⟨hl,hu⟩ := energy_variance_bound hν R
  rw [mul_assoc, mul_assoc 9]
  exact ⟨(mul_le_mul_of_nonneg_left (h R).1 (by norm_num)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left (h R).2 (by norm_num))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit
