module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ShiftedBox
import ONModel3D.QuantumFieldTheory.SpinField.Critical.AxisPowers

/-! The unscaled real spin in a centered box. Each displacement in
that same box has at least (R+1)³ realizations as an ordered pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The first coordinate of the full box sum, without a volume factor. -/
def boxReading (R : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  ∑ x ∈ box R, (σ x).val 0

def boxVariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  ∫ σ, (boxReading R σ)^2 ∂ν.toMeasure

/-- Negative fourth cumulant of this centered real reading. -/
def boxDeficit (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  3 * (boxVariance ν R)^2 - ∫ σ, (boxReading R σ)^4 ∂ν.toMeasure

theorem boxReading_eq (R : ℕ) (σ : SpinConfiguration 2) :
    boxReading R σ = weightedSpin (box R) (fun _ => 1) σ 0 := by
  simp only [boxReading, weightedSpin_apply, one_mul]

theorem centered_overlap_lower {R : ℕ} {d : Site} (hd : d ∈ box R) :
    (R+1)^3 ≤ (overlapping (box R) d).card := by
  let c : Site := fun _ => R
  have hsub (x : Site) (hx : x ∈ sampleBox (2*R+1)) : x - c ∈ box R := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
    rw [Finset.mem_Icc, Pi.sub_apply]
    dsimp only [c]
    omega
  refine (overlap_lower hd).trans (Finset.card_le_card_of_injOn (fun x => x-c) ?_
    (fun _ _ _ _ he => sub_left_injective he))
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hsub _ hx, by rw [← add_sub_assoc]; exact hsub _ hx'⟩

theorem Input.boxVariance_lower (h : Input ν) (R : ℕ) :
    ((R:ℝ)+1)^3 * boxSum ν R / 2 ≤ boxVariance ν R := by
  have hv : boxVariance ν R = spinForm ν (box R) (fun _ => 1) / 2 := by
    simp only [boxVariance,boxReading_eq,h.symmetric.integral_weightedSpin_sq h.reflected.stationary]
    norm_num
  rw [hv,Threshold.boxSum_eq,susceptibility,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hp := h.positive.twoPoint_nonneg
  have hl := shifted_overlap_le hp (box R) (box R) 0
  simp only [zero_add] at hl
  simp only [spinForm,one_mul]
  refine (Finset.sum_le_sum (fun d hd => mul_le_mul_of_nonneg_right ?_ (hp d))).trans hl
  exact_mod_cast centered_overlap_lower hd

theorem boxVariance_pos (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    0 < boxVariance ν R := by
  have h := input_of_free hν
  have hp : 0 < boxSum ν R := susceptibility_pos h.positive.twoPoint_nonneg R
  exact lt_of_lt_of_le (by positivity) (h.boxVariance_lower R)

private theorem boxMoment_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R n : ℕ) :
    (∫ σ, (boxReading R σ)^n ∂ν.toMeasure) =
      ∑ x : Fin n → ↥(box R), spinMoment ν (fun _ => 0) (fun i => (x i).val) := by
  simpa only [boxReading_eq, Finset.prod_const_one, one_mul] using
    weightedSpin_power_expansion ν (box R) (fun _ => 1) 0 n

private theorem box_pairing_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (e : Equiv.Perm (Fin 4)) :
    (∑ x : Fin 4 → ↥(box R),
      (∫ σ, (σ (x (e 0)).val).val 0 * (σ (x (e 1)).val).val 0 ∂ν.toMeasure) *
      (∫ σ, (σ (x (e 2)).val).val 0 * (σ (x (e 3)).val).val 0 ∂ν.toMeasure)) =
      (boxVariance ν R)^2 := by
  let P (z : Fin 2 → ↥(box R)) :=
    ∫ σ, (σ (z 0).val).val 0 * (σ (z 1).val).val 0 ∂ν.toMeasure
  have hp : boxVariance ν R = ∑ z, P z := by
    simpa only [boxVariance, P, spinMoment, Fin.prod_univ_two] using boxMoment_sum ν R 2
  let E : (Fin 4 → ↥(box R)) ≃ (Fin 2 → ↥(box R)) × (Fin 2 → ↥(box R)) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Fin.appendEquiv 2 2).symm
  have he := Equiv.sum_comp E (fun t => P t.1 * P t.2)
  rw [Fintype.sum_prod_type] at he
  rw [hp,sq,Finset.sum_mul_sum]
  exact he

theorem boxDeficit_eq_sum (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) :
    boxDeficit ν R =
      ∑ x : Fin 4 → ↥(box R), -latticeCumulant ν (fun i => (x i).val) := by
  simp only [boxDeficit, latticeCumulant, wickSum, neg_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [boxMoment_sum,show 3 * (boxVariance ν R)^2 =
    (boxVariance ν R)^2 + (boxVariance ν R)^2 + (boxVariance ν R)^2 by ring]
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (box_pairing_sum ν R (Equiv.refl _)).symm (box_pairing_sum ν R (Equiv.swap 1 2)).symm)
    (box_pairing_sum ν R ((Equiv.swap 1 3).trans (Equiv.swap 1 2))).symm) rfl

theorem latticeCumulant_nonpos_of_free (hν : IsFreeBoundaryState β ν) :
    ∀ x, latticeCumulant ν x ≤ 0 := by
  rw [StatisticalMechanics.free_unique hν Threshold.free_boundary]
  exact free_latticeCumulant_nonpos Threshold.beta_pos.le

theorem boxDeficit_nonneg (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    0 ≤ boxDeficit ν R := by
  rw [boxDeficit_eq_sum]
  exact Finset.sum_nonneg fun _ _ => neg_nonneg.mpr (latticeCumulant_nonpos_of_free hν _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh
end
