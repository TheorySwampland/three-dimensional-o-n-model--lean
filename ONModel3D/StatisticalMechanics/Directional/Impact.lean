module

public import ONModel3D.StatisticalMechanics.Directional.Path

/-! Sum the self-avoiding path weights to the test sites. Away from
the test set the first step removes its initial vertex, as in
ising-ii/random.md, lines 95–110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {K : Site → Site → ℝ} {S U B : Finset Site} {i : Site}

def impact (K : Site → Site → ℝ) (S U : Finset Site) (i : Site) : ℝ :=
  ∑ y ∈ S, ∑ n ∈ Finset.range U.card, path K y n U i

theorem impact_nonneg (hk : ∀ i j, 0 ≤ K i j) (S U : Finset Site) (i : Site) :
    0 ≤ impact K S U i :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun n _ => path_nonneg hk y n U i

theorem impact_mono (hk : ∀ i j, 0 ≤ K i j) (S : Finset Site) (h : U ⊆ B) (i : Site) :
    impact K S U i ≤ impact K S B i := by
  refine Finset.sum_le_sum fun y _ => ?_
  exact (Finset.sum_le_sum (s := Finset.range U.card) fun n _ => path_mono hk y n h i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Finset.card_le_card h))
      fun n _ _ => path_nonneg hk y n B i)

theorem impact_ge_one (hk : ∀ i j, 0 ≤ K i j) (hi : i ∈ U) (hs : i ∈ S) :
    1 ≤ impact K S U i := by
  have h0 : 0 ∈ Finset.range U.card := Finset.mem_range.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
  calc
    1 = path K i 0 U i := by simp [path, hi]
    _ ≤ ∑ n ∈ Finset.range U.card, path K i n U i :=
      Finset.single_le_sum (fun n _ => path_nonneg hk i n U i) h0
    _ ≤ impact K S U i := Finset.single_le_sum
      (fun y _ => Finset.sum_nonneg fun n _ => path_nonneg hk y n U i) hs

theorem impact_step (hi : i ∈ U) (hs : i ∉ S) :
    impact K S U i = ∑ j ∈ around U i, K i j * impact K S (U.erase i) j := by
  simp only [impact, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hz : path K y 0 U i = 0 := by
    simp [path, (ne_of_mem_of_not_mem hy hs).symm]
  rw [← Finset.card_erase_add_one hi, Finset.sum_range_succ', hz, add_zero]
  simp only [path_step hi]
  exact Finset.sum_comm

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
