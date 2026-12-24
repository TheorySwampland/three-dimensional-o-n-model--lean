module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Leg.Far
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Criterion
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap

/-! The fixed-leg bound used for the charge criterion. The fixed leg
may lie outside the averaging cube. This also gives a bound after
translating that cube by an arbitrary lattice displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem fixed_average (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ x y : Site, (R : ℝ) ≤ M * dist x y →
      fixedAverage ν R x y ≤ C * Real.sqrt (magnetic ν R) * Real.sqrt (harmonic ν R) := by
  obtain ⟨A,hA,ha⟩ := near_leg hν (M+1)
  obtain ⟨B,hB,hb⟩ := far_leg hν (M+1)
  refine ⟨A+B, add_pos hA hB, fun R hR x y hxy => ?_⟩
  obtain ⟨i,l,hl,hr,hd,hi⟩ := separated_axis hR hxy
  let P := fun u : Site => u-x ∈ box (l/2)
  have hs := ha l R hl hr hd x y i hi ((box R).filter P)
    (fun _ hu => (Finset.mem_filter.mp hu).2)
  have ht := hb l R hl hr hd x y i hi ((box R).filter (fun u => ¬P u))
    (Finset.filter_subset _ _) (fun _ hu => (Finset.mem_filter.mp hu).2)
  rw [fixedAverage, ← Finset.sum_filter_add_sum_filter_not (box R) P,
    mul_add, add_mul, add_mul]
  exact add_le_add hs ht

theorem fixed_leg_bound (hν : IsFreeBoundaryState β ν) : Charge.FixedLegBound ν := by
  intro M
  obtain ⟨C,hC,h⟩ := fixed_average hν M
  exact ⟨C,hC,fun R hR x _ y _ => h R hR x y⟩

theorem shifted_leg (hν : IsFreeBoundaryState β ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 0 < R → ∀ x y p : Site, (R : ℝ) ≤ M * dist x y →
      (∑ u ∈ box R, Bridge.fourPoint ν x x y (p+u)) ≤
        C * boxSum ν R * Real.sqrt (harmonic ν R) := by
  obtain ⟨A,hA,ha⟩ := fixed_average hν M
  obtain ⟨B,hB,hb⟩ := Charge.Lower.variance_upper hν
  refine ⟨A * Real.sqrt B,by positivity,fun R hR x y p hxy => ?_⟩
  have hs := ha R hR (x-p) (y-p) (by rwa [dist_sub_right])
  have he (u : Site) : Bridge.fourPoint ν (x-p) (x-p) (y-p) u =
      Bridge.fourPoint ν x x y (p+u) := by
    rw [free_unique hν Threshold.free_boundary]
    simpa only [sub_add_cancel, add_comm u p] using
      (Residence.fourPoint_translate (x-p) (x-p) (y-p) u p).symm
  simp only [fixedAverage, he, Charge.weight, inv_mul_le_iff₀
    (Real.sqrt_pos.mpr (Charge.variance_pos hν R))] at hs
  refine hs.trans ?_
  have hm := magnetic_pos hν R
  have hx := Threshold.boxSum_pos hν R
  have hv : 0 < ((box R).card : ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have hu : Real.sqrt (Charge.variance ν R) * Real.sqrt (magnetic ν R) ≤
      Real.sqrt B * boxSum ν R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Charge.variance_pos hν _).le, Real.sq_sqrt hm.le, mul_pow,
      Real.sq_sqrt hB.le]
    refine (mul_le_mul_of_nonneg_right (hb R hR) hm.le).trans_eq ?_
    unfold magnetic
    field_simp
  calc
    _ = A * (Real.sqrt (Charge.variance ν R) * Real.sqrt (magnetic ν R)) *
        Real.sqrt (harmonic ν R) := by ring
    _ ≤ A * (Real.sqrt B * boxSum ν R) * Real.sqrt (harmonic ν R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hA.le) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
