module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Expand

/-! The mixed-block expansion pays a cost per occupied slot. The number of
partitions is bounded before summing over subsets of occupied slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition Table.Symmetric

variable {m b : ℕ} {A : Finset (Slot m b)} {V : Type} [DecidableEq V] [Fintype V]
    {L : (Fin b → V) → ℝ} {Z : (↥(Aᶜ) → V) → ℝ} {K : Family (Slot m b) V} {c : ℝ}

/-- Each mixed cumulant can be used between any two nonempty groups. -/
def Mixed (K : Family (Slot m b) V) (c : ℝ) : Prop :=
  ∀ B, ¬Within Prod.fst B → ∀ (s : ↥B → Prop) [DecidablePred s],
    (∃ i, s i) → (∃ i, ¬s i) → Bound (bend s (K B)) (c^#B)

theorem part_bound (hK : Mixed K c) (hc : 0 ≤ c)
    (hZ : IsSymmetric Z) (hL : size L ≤ 1) (π : Finpartition A) :
    |∑ x : Slot m b → V, Table.Symmetric.power L x * Z (fun a => x a.val) *
      ∏ B ∈ π.parts, cross Prod.fst (coefficients K x) B| ≤
        c^#A * (size Z * size (symmetrize (Table.Symmetric.power (I := Fin (spare A)) L))) := by
  by_cases hπ : ∀ B ∈ π.parts, ¬Within Prod.fst B
  swap
  · push Not at hπ
    obtain ⟨B,hB,h⟩ := hπ
    have he (x) : ∏ U ∈ π.parts, cross Prod.fst (coefficients K x) U = 0 :=
      prod_eq_zero hB (ite_eq_right (not_not.mpr h))
    simp only [he,mul_zero,sum_const_zero,abs_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (size_nonneg _) (size_nonneg _))
  have he (x) : ∏ B ∈ π.parts, cross Prod.fst (coefficients K x) B =
      ∏ B ∈ π.parts, K B fun a => x a.val :=
    prod_congr rfl fun B hB => ite_eq_left (hπ _ hB)
  have hc' : ∏ B ∈ π.parts, c^#B = c^#A := by
    simpa only [prod_const] using prod_part π (fun _ => c)
  simp_rw [he]
  refine (ordered _ _ _ hZ π (fun B => c^#B) hL
    (fun B hb => hK B (hπ _ hb)) hπ).trans_eq ?_
  rw [hc']

theorem mixed_bound (hK : Mixed K c) (hc : 0 ≤ c)
    (hZ : IsSymmetric Z) (hL : size L ≤ 1) :
    |∑ x : Slot m b → V, Table.Symmetric.power L x * Z (fun a => x a.val) *
      expo (cross Prod.fst (coefficients K x)) A| ≤
        (#A:ℝ)^#A * (c^#A * (size Z *
          size (symmetrize (Table.Symmetric.power (I := Fin (spare A)) L)))) := by
  simp only [expo,mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun π _ =>
    part_bound hK hc hZ hL π).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_partition_le _)
    (mul_nonneg (by positivity) (mul_nonneg (size_nonneg _) (size_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
