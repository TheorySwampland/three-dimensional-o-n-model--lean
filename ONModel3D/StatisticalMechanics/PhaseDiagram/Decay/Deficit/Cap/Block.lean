module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Major
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition.Growth

/-! Restricting a tensor product to the group of admissible positions. A marked
slot contributes its width only in the block to which it belongs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset

open Table.Partition (Family part prod_part prod_factor)

variable {r : ℕ} {B D : Finset (Fin r)} {V W : Type}

theorem factor_nonneg (e : Fin r) {u : ℝ} (hu : 0 ≤ u) (B : Finset (Fin r)) :
    0 ≤ factor e u B := by unfold factor; split_ifs <;> positivity

theorem factor_prod (e : Fin r) (u d : ℝ) (π : Finpartition B) :
    (∏ C : π.parts, factor e u C.val * d ^ #C.val) = factor e u B * d ^ #B := by
  unfold factor
  simp only [← prod_factor d u e]
  rw [prod_coe_sort π.parts (fun C => ∏ i ∈ C, Table.Partition.factor d u e i),prod_part]

theorem factor_split (e : Fin r) (u : ℝ) (h : D ⊆ B) :
    factor e u D * factor e u (B \ D) = factor e u B := by
  unfold factor
  by_cases he : e ∈ D
  · simp [he,h he]
  simp [he]

theorem mask_part (M : Fin r → V → Prop) (π : Finpartition B) (x : ↥B → V) :
    mask M B x = ∏ C : π.parts, mask M C.val (part π C x) := by
  classical
  by_cases h : ∀ i : ↥B, M i (x i)
  · rw [mask,ite_eq_left h]
    refine (prod_eq_one fun C _ => ?_).symm
    unfold mask
    exact ite_eq_left (fun i : ↥C.val => h ⟨i,π.subset C.2 i.2⟩)
  rw [mask,ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hi' := mem_biUnion.mp (show i.val ∈ π.parts.biUnion id from by rw [π.biUnion_parts]; exact i.2)
  obtain ⟨C,hC,hiC⟩ := hi'
  refine (prod_eq_zero (mem_univ (⟨C,hC⟩ : π.parts)) ?_).symm
  rw [mask]
  exact ite_eq_right fun h => hi (h ⟨i,hiC⟩)

/-- The two position lists of a split. -/
def split (h : D ⊆ B) (x : ↥B → V) : (↥D → V) × (↥(B \ D) → V) :=
  (fun i => x ⟨i,h i.2⟩,fun i => x ⟨i,sdiff_subset i.2⟩)

theorem split_injective (h : D ⊆ B) : Function.Injective (split (V := V) h) := by
  intro x y e
  funext i
  by_cases hi : i.val ∈ D
  · exact congrFun (congrArg Prod.fst e) ⟨i,hi⟩
  exact congrFun (congrArg Prod.snd e) ⟨i,mem_sdiff.mpr ⟨i.2,hi⟩⟩

theorem mask_split (M : Fin r → V → Prop) (h : D ⊆ B) (x : ↥B → V) :
    mask M B x = mask M D (split h x).1 * mask M (B \ D) (split h x).2 := by
  classical
  have e : (∀ i : ↥B, M i (x i)) ↔ (∀ i : ↥D, M i ((split h x).1 i)) ∧
      ∀ i : ↥(B \ D), M i ((split h x).2 i) := by
    refine ⟨fun H => ⟨fun i => H ⟨i,h i.2⟩,fun i => H ⟨i,sdiff_subset i.2⟩⟩,fun H i => ?_⟩
    by_cases hi : i.val ∈ D
    · exact H.1 ⟨i,hi⟩
    exact H.2 ⟨i,mem_sdiff.mpr ⟨i.2,hi⟩⟩
  simp only [mask,e]
  split_ifs <;> simp_all

variable [Fintype V] [DecidableEq V]

theorem Major.blocks (π : Finpartition B) {X : ∀ C : π.parts, W → (↥C.val → V) → ℝ}
    {a : π.parts → ℝ} (h : ∀ C, Major (X C) (a C)) :
    Major (fun t (x : ↥B → V) => ∏ C : π.parts, X C t (part π C x)) (∏ C, a C) :=
  (Major.pi h).reindex _ (Table.Partition.sort (V := V) π.equivSigmaParts.symm).injective

theorem Major.partition (M : Fin r → V → Prop) (π : Finpartition B) (e : Fin r) (u d : ℝ)
    {X : W → Family (Fin r) V}
    (h : ∀ C ∈ π.parts, Major (fun t x => mask M C x * X t C x) (factor e u C * d ^ #C)) :
    Major (fun t (x : ↥B → V) => mask M B x * ∏ C : π.parts, X t C.val (part π C x))
      (factor e u B * d ^ #B) := by
  have h₁ := Major.blocks (V := V) π
    (X := fun C t x => mask M C.val x * X t C.val x)
    (a := fun C => factor e u C.val * d ^ #C.val) (fun C => h C.val C.property)
  rw [factor_prod] at h₁
  simp only [prod_mul_distrib,← mask_part] at h₁
  exact h₁

/-- Exponentiating small coefficients. The cost `r⁻¹` per differentiated slot
pays the number of partitions exactly. -/
theorem Major.exp (M : Fin r → V → Prop) (e : Fin r) {u : ℝ} (hu : 0 ≤ u)
    {X : W → Family (Fin r) V}
    (h : ∀ C : Finset (Fin r), C.Nonempty →
      Major (fun t x => mask M C x * X t C x) (factor e u C * (r:ℝ)⁻¹ ^ #C))
    (B : Finset (Fin r)) :
    Major (fun t x => mask M B x * (X t).exp B x) (factor e u B) := by
  have hr : (0:ℝ) < r := Nat.cast_pos.mpr (Nat.zero_le e.val |>.trans_lt e.isLt)
  have hv := factor_nonneg e hu B
  have h₁ := Major.sum (univ : Finset (Finpartition B))
    (mul_nonneg hv (pow_nonneg (inv_nonneg.mpr hr.le) #B))
    (V := fun π t x => mask M B x * ∏ C : π.parts, X t C.val (part π C x))
    fun π _ => Major.partition M π e u _ fun C hC => h C (π.nonempty_of_mem_parts hC)
  have h₂ : (#B:ℝ) ≤ r := by exact_mod_cast (card_le_univ B).trans_eq (Fintype.card_fin r)
  have h₃ : (Fintype.card (Finpartition B) : ℝ) ≤ (r:ℝ)^#B :=
    (Table.Partition.card_partition_le B).trans (pow_le_pow_left₀ (by positivity) h₂ _)
  simp only [Table.Partition.Family.exp,Table.Partition.Family.expo_at,mul_sum]
  refine h₁.mono ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq ?_
  rw [inv_pow,mul_left_comm,mul_inv_cancel₀ (by positivity),mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
