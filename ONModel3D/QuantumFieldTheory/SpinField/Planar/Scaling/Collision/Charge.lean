module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge.Basic
import Mathlib.Tactic.Abel

/-! First-pair removal for labeled complex moments. The full free-state
leg exchange already sums over occurrences, so equal labels keep all
their multiplicities. Iteration also gives charge neutrality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Bridge.Arm
open NonGaussian.Threshold (betaChi_pos free_at_chi)

variable {ν : State}

theorem siteMoment_symm (hν : IsFreeBoundaryState betaChi ν) (p n : List Site) :
    siteMoment ν p n = siteMoment ν n p := by
  rw [siteMoment_real hν p n, siteMoment_real hν n p, siteMoment_re, siteMoment_re,
    ← readCharge_inv ν (labels p / labels n), inv_div]

private theorem dipole (hν : IsFreeBoundaryState betaChi ν) (a b : Site) :
    readCharge ν (XY.evaluation a / XY.evaluation b) = twoPoint ν (a - b) := by
  rw [free_unique hν free_at_chi, ← readCharge_inv, inv_div, freeState_dipole betaChi_pos.le]
  rfl

theorem siteMoment_singleton (hν : IsFreeBoundaryState betaChi ν) (a b : Site) :
    siteMoment ν [a] [b] = (twoPoint ν (a - b) : ℂ) := by
  rw [siteMoment_real hν, siteMoment_re, labels_cons, labels_cons, labels_nil,
    mul_one, mul_one, dipole hν]

/-- Remove the first positive leg and any single negative leg. Repeated
sites are counted once for each occurrence on the right. -/
theorem siteMoment_remove (hν : IsFreeBoundaryState betaChi ν) (a : Site) (p n : List Site) :
    (siteMoment ν (a :: p) n).re ≤
      (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum := by
  have h := freeState_leg betaChi_pos.le ((local_labels (a :: p)).div (local_labels n))
    local_one a p n (div_one _)
  rw [← free_unique hν free_at_chi, readCharge_one, mul_one] at h
  rw [siteMoment_re]
  refine h.trans_eq (legSum_congr fun b hb => ?_)
  have he : labels n = XY.evaluation b * labels (n.erase b) :=
    (List.prod_map_erase XY.evaluation hb).symm
  have hr : labels (a :: p) / labels n * XY.evaluation b / XY.evaluation a =
      labels p / labels (n.erase b) := by
    rw [labels_cons, he]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  rw [hr, one_mul, dipole hν, siteMoment_re, mul_comm]

private theorem excess_zero (hν : IsFreeBoundaryState betaChi ν) (p n : List Site)
    (h : n.length < p.length) : siteMoment ν p n = 0 := by
  induction p generalizing n with
  | nil => simp at h
  | cons a p ih =>
    have he : (n.map fun b => twoPoint ν (a - b) * (siteMoment ν p (n.erase b)).re).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hn : 0 < n.length := List.length_pos_of_mem hb
      have hlt : (n.erase b).length < p.length := by
        rw [List.length_erase_of_mem hb]
        rw [List.length_cons] at h
        omega
      rw [ih _ hlt, Complex.zero_re, mul_zero]
    have hz := le_antisymm ((siteMoment_remove hν a p n).trans_eq he)
      (siteMoment_nonneg hν (a :: p) n)
    rw [siteMoment_real hν, hz, Complex.ofReal_zero]

theorem siteMoment_unbalanced (hν : IsFreeBoundaryState betaChi ν) {p n : List Site}
    (hne : p.length ≠ n.length) : siteMoment ν p n = 0 := by
  rcases hne.lt_or_gt with h | h
  · rw [siteMoment_symm hν, excess_zero hν _ _ h]
  · exact excess_zero hν p n h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
