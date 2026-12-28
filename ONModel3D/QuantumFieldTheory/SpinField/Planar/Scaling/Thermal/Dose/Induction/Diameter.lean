module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Cluster

/-! At order m+1 the m-th neighbor of each label is a farthest
other label. Hence every such radius lies between half the diameter
and the diameter, including repeated positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Finset Forest Cumulant
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ} {D : ℝ}
  {x : I → LatticeBond} {r : I → ℝ}

def Diameter (x : I → LatticeBond) (D : ℝ) : Prop :=
  (∀ i j, gap (x i) (x j) ≤ D) ∧ ∃ i j, gap (x i) (x j) = D

omit [Fintype I] [DecidableEq I] in
theorem Diameter.pos (hd : Diameter x D) : 0 < D := by
  obtain ⟨i,j,he⟩ := hd.2
  exact (gap_pos (x i) (x j)).trans_eq he

omit [DecidableEq I] in
theorem diameter [Nonempty I] (x : I → LatticeBond) : ∃ D, Diameter x D := by
  obtain ⟨⟨i,j⟩,_,hm⟩ := exists_max_image (univ : Finset (I × I))
    (fun p => gap (x p.1) (x p.2)) univ_nonempty
  exact ⟨gap (x i) (x j),fun a b => hm (a,b) (mem_univ _),i,j,rfl⟩

theorem Diameter.half (hd : Diameter x D) (hm : 0 < m) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (z : I) : D ≤ 2 * r z := by
  by_cases h : r z < D
  · let A := univ.filter fun j => z ≠ j ∧ gap (x z) (x j) ≤ r z
    have hc : m ≤ A.card := (hr.1 z).2 h
    have he : A = univ.erase z := by
      apply eq_of_subset_of_card_le
      · exact fun j hj => mem_erase.mpr ⟨(mem_filter.mp hj).2.1.symm,mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _),card_univ,hi,Nat.succ_sub_one]
        exact hc
    have hz (i : I) : gap (x i) (x z) ≤ r z := by
      by_cases hi : i = z
      · obtain ⟨j,hj⟩ := card_pos.mp (hm.trans_le hc)
        rw [hi]
        exact (by simp [gap] : gap (x z) (x z) = 1).le.trans
          ((gap_one ..).trans (mem_filter.mp hj).2.2)
      · have hi' : i ∈ A := he.symm ▸ mem_erase.mpr ⟨hi,mem_univ _⟩
        rw [gap_comm]
        exact (mem_filter.mp hi').2.2
    obtain ⟨i,j,hD⟩ := hd.2
    rw [← hD,two_mul]
    exact (gap_triangle _ _ (x z)).trans (add_le_add (hz i) (hz j))
  · linarith only [h,(hr.1 z).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
