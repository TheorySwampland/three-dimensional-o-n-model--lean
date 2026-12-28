module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! The distant-bond functional is bounded in the true wall norm.
Both factors are first projected onto their own cubic walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical Finset MeasureTheory NonGaussian Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {f : RealTest} {s : Set ℝ} {r n : ℕ} {F : Observable} {C U A : ℝ}

private theorem translate_reference (hν : IsFreeBoundaryState betaChi ν)
    (x : Site) (σ : SpinConfiguration 2) :
    reference ν (shift x σ) = Unit.U ν x σ := by
  have ht := (NonGaussian.Threshold.reflected hν).1.stationary
  simp only [reference,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    readings_bondValue ht,bondValue_apply,target,shift,zero_add,add_zero]

private theorem apart (hn : 0 < n) : Apart ![0,site n] n := by
  have h : 16 * (n : ℝ) < dist (0 : Site) (site n) := by
    have he := norm_le_pi_norm (site n) 1
    have he' : 20 * (n : ℝ) ≤ ‖site n‖ := by
      rw [Int.norm_eq_abs] at he
      simpa [site] using he
    rw [dist_zero_left]
    linarith only [he', (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h | exact h.trans_eq (dist_comm ..)

theorem two (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hn : 0 < n) (hr : r ≤ n) (h : Test ν r F) :
    |∫ σ, F σ * Unit.U ν (site n) σ ∂ν.toMeasure| ≤
      C^2 * (prediction F n * prediction (reference ν) n) := by
  let X : Fin 2 → Observable := ![F,reference ν]
  have hb : ∀ i, IsBoundedObservable (X i) := by
    intro i
    fin_cases i
    · exact h.scalar.bounded
    · exact reference_bounded ν
  have hd : ∀ i, DependsOn (X i) (box n : Set Site) := by
    intro i
    fin_cases i
    · exact h.support.mono (coe_subset.mpr (Cut.box_subset (by omega)))
    · exact reference_support ν hn
  have he := (wall_bound hν hC hn hc (apart hn)).estimate hν hn (apart hn) hb hd
  have hp (σ) : boxWord ![0,site n] X σ = F σ * Unit.U ν (site n) σ := by
    rw [boxWord,Fin.prod_univ_two]
    change F (shift 0 σ) * reference ν (shift (site n) σ) = _
    rw [translate_reference hν,show shift 0 σ = σ by funext; simp [shift]]
  simp_rw [hp,Fin.prod_univ_two] at he
  exact he

def size (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (F : Observable) : ℝ :=
  prediction F n / Unit.p ν n

theorem size_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
    (F : Observable) : 0 ≤ size ν n F :=
  div_nonneg (prediction_nonneg ..) (Unit.p_nonneg ..)

theorem meter_bound (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hU : 0 < U) (hu : size ν n (reference ν) ≤ U)
    (ha : Unit.p ν n ≤ A * Unit.p ν (20*n))
    (hn : 0 < n) (hr : r ≤ n) (h : Test ν r F) :
    |meter ν n F| ≤ C^2 * U * A^2 * size ν n F := by
  have hp := Unit.p_pos hν n
  have hp' := Unit.p_pos hν (20*n)
  have hf := size_nonneg ν n F
  have he := (div_le_iff₀ hp).mp hu
  rw [meter,abs_div,abs_of_pos (pow_pos hp' _),div_le_iff₀ (pow_pos hp' _)]
  calc
    _ ≤ _ := two hν hC hc hn hr h
    _ ≤ C^2 * (prediction F n * (U * Unit.p ν n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (prediction_nonneg ..)) (sq_nonneg _)
    _ = C^2 * U * size ν n F * Unit.p ν n ^ 2 := by
      unfold size
      field_simp
    _ ≤ C^2 * U * size ν n F * (A * Unit.p ν (20*n))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha _) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
end
