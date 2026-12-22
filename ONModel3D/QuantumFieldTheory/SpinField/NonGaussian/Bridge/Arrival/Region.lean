module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Support
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Occupation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! Uniform row bounds for any remaining graph in a finite free
region. The summation is over actual vertices of that region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open MeasureTheory StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {q : ↥Λ → ℝ}

local notation "g" => freeGraph betaChi_pos.le Λ

theorem response_le_twoPoint (hν : IsFreeBoundaryState betaChi ν)
    (hq : q ≤ 1) (a b : ↥Λ) : response g q a b ≤ twoPoint ν (b.val-a.val) := by
  refine (response_mono g hq a b).trans ?_
  rw [response_comm,response_one]
  refine (Occupation.full hν _).trans ?_
  rw [map_div,Arm.relabel_evaluation,Arm.relabel_evaluation,Dipole.corr_dipole hν]

theorem sum_response_le (hν : IsFreeBoundaryState betaChi ν)
    (hq : q ≤ 1) (a : ↥Λ) {s : Finset ↥Λ} {R : ℕ}
    (hs : ∀ j ∈ s, j.val - a.val ∈ box R) :
    ∑ j ∈ s, response g q a j ≤ boxSum ν R := by
  refine Finset.sum_le_sum_of_injOn (fun j : ↥Λ => j.val - a.val)
    (fun _ _ _ _ h => Subtype.ext (sub_left_inj.mp h)) ?_
    (fun j _ => response_le_twoPoint hν hq a j) (fun _ _ _ => twoPoint_nonneg hν _)
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact hs j hj

theorem sum_ordinary_le (hν : IsFreeBoundaryState betaChi ν)
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (a : ↥Λ) {s : Finset ↥Λ} {R : ℕ}
    (hs : ∀ j ∈ s, j.val - a.val ∈ box R) :
    (∑ j ∈ s, ∑' w, ordinary g q a j w) ≤ ENNReal.ofReal (boxSum ν R) := by
  simp_rw [ordinary_total g h0]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => response_nonneg g q a j)]
  exact ENNReal.ofReal_le_ofReal (sum_response_le hν h1 a hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
