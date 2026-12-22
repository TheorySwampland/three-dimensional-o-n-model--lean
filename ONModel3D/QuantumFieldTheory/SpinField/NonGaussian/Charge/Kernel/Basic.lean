module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! Positivity and translation of the second harmonic in the actual
infinite-volume free state. No decay or record hypothesis enters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem continuous_dipole (x y : Site) :
    Continuous fun σ : SpinConfiguration 2 => XY.re ((XY.point (σ x) / XY.point (σ y)) ^ 2) :=
  XY.continuous_re.comp (((XY.point.continuous.comp (continuous_apply x)).div'
    (XY.point.continuous.comp (continuous_apply y))).pow 2)

theorem integral_kernel (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    (∫ σ, XY.re ((XY.point (σ x) / XY.point (σ y)) ^ 2) ∂ν.toMeasure) = kernel ν (x-y) := by
  have he := integral_translate y ν (continuous_dipole (x-y) 0)
  rw [(translationInvariant_iff _).mp (Threshold.state_of_free hν).stationary y] at he
  simpa only [kernel,shift,add_zero,add_sub_cancel] using he.symm

theorem kernel_neg (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    kernel ν (-x) = kernel ν x := by
  rw [← zero_sub x,← integral_kernel hν,kernel]
  apply integral_congr_ae
  filter_upwards with σ
  rw [← inv_div,inv_pow,XY.re,Circle.coe_inv_eq_conj,Complex.conj_re]
  rfl

@[simp] theorem kernel_zero (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    kernel ν 0 = 1 := by
  simp [kernel,XY.re]

/-- The comparison at the same temperature allows the left test to carry
any phase. Aligning it gives a bound by the real moment. -/
theorem moment_nonneg (hν : IsFreeBoundaryState betaChi ν) {S : Finset Site}
    (p : XY.Charge ↥S) : 0 ≤ (XY.moment ν p).re := by
  rw [free_unique hν Threshold.free_at_chi]
  obtain ⟨z,hz⟩ := XY.exists_align (XY.moment (XY.freeState betaChi) p)
  have h := XY.free_cluster_le Threshold.betaChi_pos.le le_rfl
    eventually_subset_box (XY.freeState_cluster betaChi)
    eventually_subset_box (XY.freeState_cluster betaChi) p z
  rw [XY.readings_charge,XY.readings_charge_one,hz,Complex.ofReal_re] at h
  exact (norm_nonneg _).trans h

theorem kernel_nonneg (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    0 ≤ kernel ν x := by
  let S : Finset Site := {x,0}
  let a : ↥S := ⟨x,by simp [S]⟩
  let b : ↥S := ⟨0,by simp [S]⟩
  have h := moment_nonneg hν ((XY.evaluation a / XY.evaluation b) ^ 2)
  rw [← XY.readings_charge_one,readings] at h
  refine h.trans_eq (integral_congr_ae ?_)
  filter_upwards with σ
  change XY.re ((XY.point (σ x) / XY.point (σ 0)) ^ 2 * 1) = _
  rw [mul_one]

theorem one_le_mass (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) : 1 ≤ mass ν R := by
  have h0 : (0 : Site) ∈ box R := by simp [box,Fintype.mem_piFinset]
  simpa only [kernel_zero,mass] using
    Finset.single_le_sum (f := kernel ν) (fun x _ => kernel_nonneg hν x) h0

theorem mass_pos (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) : 0 < mass ν R :=
  zero_lt_one.trans_le (one_le_mass hν R)

theorem mass_mono (hν : IsFreeBoundaryState betaChi ν) : Monotone (mass ν) := by
  intro r R hr
  exact Finset.sum_le_sum_of_subset_of_nonneg (Critical.Cut.box_subset hr)
    (fun x _ _ => kernel_nonneg hν x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
