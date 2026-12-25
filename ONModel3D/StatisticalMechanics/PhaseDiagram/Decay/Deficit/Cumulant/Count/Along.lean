module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Direction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Order

/-! The rank of the rows along a layer: three directions of a vertex with different partners give
at least `5 / 4` for every vertex, lemma 11 of research/phase-diagram/work/deficit-merge.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset Module
open Table.Rank

variable {V : Type} [DecidableEq V]

theorem along_one (m : Fin 3) : direction (along m) ≠ 0 := fun h => by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases m <;> simp [direction, integer, along] at h1 h2

theorem along_two {m n : Fin 3} (h : m ≠ n) :
    LinearIndependent ℝ ![direction (along m), direction (along n)] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  fin_cases m <;> fin_cases n <;> simp [direction, integer, along] at h h1 h2 ⊢ <;>
    first | exact ⟨h1, h2⟩ | exact ⟨h2, h1⟩ | (constructor <;> linarith)

/-- The rank of the directions with a partner in `A`. -/
theorem along_rank {π : Fin 3 → V} {A : Finset V}
    (hA : A ⊆ univ.image π) :
    min #A 2 ≤ finrank ℝ (Submodule.span ℝ {v | ∃ m, π m ∈ A ∧ direction (along m) = v}) := by
  set D := Submodule.span ℝ {v | ∃ m, π m ∈ A ∧ direction (along m) = v}
  rcases Nat.lt_or_ge #A 2 with h | h
  · rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp
    · obtain ⟨m, -, rfl⟩ := mem_image.1 (hA hv)
      have h1 : 0 < finrank ℝ D := finrank_pos_iff_exists_ne_zero.2
        ⟨⟨_, Submodule.subset_span ⟨m, hv, rfl⟩⟩, fun e => along_one m (congrArg Subtype.val e)⟩
      omega
  · obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.1 (by omega : 1 < #A)
    obtain ⟨m, -, rfl⟩ := mem_image.1 (hA hv)
    obtain ⟨n, -, rfl⟩ := mem_image.1 (hA hw)
    have h1 := finrank_span_eq_card (along_two fun e : m = n => hvw (by rw [e]))
    rw [Fintype.card_fin] at h1
    have h2 : finrank ℝ (Submodule.span ℝ (Set.range ![direction (along m), direction (along n)])) ≤
        finrank ℝ D := Submodule.finrank_mono (Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [⟨m, hv, rfl⟩, ⟨n, hw, rfl⟩]))
    omega

omit [DecidableEq V] in
theorem average_card {P : Finset V} (hP : #P = 3) {f : Finset V → ℝ}
    (hf : ∀ A ⊆ P, (min #A 2 : ℕ) ≤ f A) : 5/4 ≤ average f P := by
  have h1 : ∑ A ∈ P.powerset, ((#A).factorial * (#P - #A).factorial : ℕ) * ((min #A 2 : ℕ) : ℝ) ≤
      ∑ A ∈ P.powerset, ((#A).factorial * (#P - #A).factorial : ℕ) * f A :=
    sum_le_sum fun A hA => mul_le_mul_of_nonneg_left (hf A (mem_powerset.1 hA)) (Nat.cast_nonneg _)
  rw [sum_powerset_apply_card (fun k => ((k.factorial * (#P - k).factorial : ℕ) : ℝ) *
    ((min k 2 : ℕ) : ℝ)), hP] at h1
  rw [average, hP, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  norm_num [sum_range_succ, Nat.factorial, Nat.choose]

variable [Fintype V]

/-- Lemma 11. The vertices of `B` have three different partners, the rows have the directions along
the layer at their own vertex, and vanish outside of it and the partner. -/
theorem along_bound (B : Finset V) (π : V → Fin 3 → V) (row : V → Fin 3 → V → Fin 3 → ℝ)
    (hπ : ∀ i ∈ B, Function.Injective (π i)) (hne : ∀ i ∈ B, ∀ m, π i m ≠ i)
    (hself : ∀ i ∈ B, ∀ m, row i m i = direction (along m))
    (hzero : ∀ i ∈ B, ∀ m k, k ≠ i → k ≠ π i m → row i m k = 0) :
    5/4 * (#B : ℝ) ≤ finrank ℝ (Submodule.span ℝ {w | ∃ i ∈ B, ∃ m, row i m = w}) := by
  let T (i j : V) : Set (V → Fin 3 → ℝ) := {w | i ∈ B ∧ ∃ m, π i m = j ∧ row i m = w}
  have hT : ∀ i j, ∀ w ∈ T i j, ∀ k, k ≠ i → k ≠ j → w k = 0 := by
    rintro i j w ⟨hi, m, rfl, rfl⟩ k h1 h2
    exact hzero i hi m k h1 h2
  let ψ (i : V) (P : Finset V) : ℝ :=
    average (fun A => own T i A) (P ∩ if i ∈ B then univ.image (π i) else ∅)
  have hl (i : V) : Lower T i (ψ i) := lower_average fun j hj => by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro w ⟨hi, m, rfl, -⟩
    rw [ite_eq_left hi] at hj
    exact hj (mem_image_of_mem _ (mem_univ m))
  have hnn (i : V) (P : Finset V) : 0 ≤ ψ i P := by
    refine div_nonneg (sum_nonneg fun A _ => ?_) (Nat.cast_nonneg _)
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h5 (i : V) (hi : i ∈ B) : 5/4 ≤ ψ i (univ.erase i) := by
    have e : univ.erase i ∩ (if i ∈ B then univ.image (π i) else ∅) = univ.image (π i) := by
      rw [ite_eq_left hi, inter_eq_right]
      intro v hv
      obtain ⟨m, -, rfl⟩ := mem_image.1 hv
      exact mem_erase.2 ⟨hne i hi m, mem_univ _⟩
    change 5/4 ≤ average _ _
    rw [e]
    refine average_card (by rw [card_image_of_injective _ (hπ i hi), card_univ, Fintype.card_fin])
      fun A hA => ?_
    have es : {v | ∃ m, π i m ∈ A ∧ direction (along m) = v} =
        {v : Fin 3 → ℝ | ∃ j ∈ A, ∃ w ∈ T i j, w i = v} := ?_
    · have h := along_rank hA
      rw [es] at h
      exact Nat.cast_le.2 h
    ext v
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨_, hm, _, ⟨hi, m, rfl, rfl⟩, hself i hi m⟩
    · rintro ⟨j, hj, w, ⟨-, m, rfl, rfl⟩, rfl⟩; exact ⟨m, hj, (hself i hi m).symm⟩
  have h6 := order_bound T hT ψ hl univ
  have h7 : 5/4 * (#B : ℝ) ≤ ∑ i, ψ i (univ.erase i) := by
    calc 5/4 * (#B : ℝ) = ∑ _i ∈ B, (5/4 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ B, ψ i (univ.erase i) := sum_le_sum h5
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ B) fun i _ _ => hnn i _
  refine (h7.trans h6).trans (Nat.cast_le.2 (Submodule.finrank_mono (Submodule.span_mono ?_)))
  rintro w ⟨i, -, j, -, hi, m, -, rfl⟩
  exact ⟨i, hi, m, rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
