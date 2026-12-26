module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Order

/-! Sequential contraction of the incident tensors. Each step sees only the slots
still active at that cut. In particular it pays its operator bound just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Symmetric

variable {J I V : Type} [DecidableEq J] [Fintype J] [DecidableEq I]
  [DecidableEq V] [Fintype V] {f : I → (J → V) → ℝ} {c : I → ℝ}

namespace Order

variable (τ : Order J I)

theorem contract (h : ∀ i, Step (τ.incident i) (τ.inputs i) (f i) (c i))
    (s : Finset I) (hs : τ.Lower s) :
    Current (τ.live s) (sumOver (τ.closed s) fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, c i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have ht : τ.closed ∅ = ∅ := by ext; simp
    have hk : τ.live ∅ = ∅ := by ext; simp
    simp only [ht,hk,prod_empty]
    refine ⟨?_,zero_le_one,fun x => ?_⟩
    · exact fun x y _ => by rw [sumOver_empty,sumOver_empty]
    · simp only [sumOver_empty,le_refl]
  obtain ⟨i,hi,hm⟩ := s.exists_max_image τ.time hne
  have h₀ := ih (s.erase i) (erase_ssubset hi) (τ.lower_erase s i hs hm)
  have h₁ := (h i).apply h₀ (τ.current_input s i hs hi) (τ.current_output s i)
  rw [← τ.live_step s i hi hm,mul_prod_erase _ _ hi] at h₁
  refine Eq.mp (congrArg (fun F => Current (τ.live s) F (∏ i ∈ s, c i)) ?_) h₁
  have hd : Disjoint (τ.inputs i) (τ.closed (s.erase i)) :=
    (τ.no_past s i hm).mono_left (h i).input
  have he (x : J → V) : ∏ j ∈ s, f j x = (∏ j ∈ s.erase i, f j x) * f i x :=
    (prod_erase_mul s (fun j => f j x) hi).symm
  funext x
  rw [τ.closed_step s i hi,sumOver_union hd]
  simp_rw [he]
  rw [sumOver_fixed (h i).support (τ.no_past _ _ hm)]

variable [Fintype I]

theorem all (h : ∀ i, Step (τ.incident i) (τ.inputs i) (f i) (c i)) :
    |∑ x : J → V, ∏ i, f i x| ≤ ∏ i, c i := by
  have hs : τ.Lower univ := fun _ _ _ _ => mem_univ _
  have hc := τ.contract h univ hs
  rcases isEmpty_or_nonempty (J → V) with he | ⟨⟨x⟩⟩
  · simpa only [univ_eq_empty,sum_empty,abs_zero] using hc.nonneg
  have h₁ : τ.live univ = ∅ := by ext; simp
  have h₂ : τ.closed univ = univ := by ext; simp
  have h₃ := hc.bound x
  rw [h₁,sumOver_empty,h₂,sumOver_univ] at h₃
  exact le_of_sq_le_sq (by rwa [sq_abs]) hc.nonneg

end Order

variable [Fintype I]

/-- The input slots of one factor, determined by all earlier factors. -/
def incoming (D : I → Finset J) (t : I → ℕ) (i : I) : Finset J :=
  (D i).filter fun a => ∃ j, a ∈ D j ∧ t j < t i

theorem run (D : I → Finset J) (t : I → ℕ)
    (h : ∀ a, ∃ i j, t i < t j ∧ ∀ k, a ∈ D k ↔ i = k ∨ j = k)
    (hf : ∀ i, Step (D i) (incoming D t i) (f i) (c i)) :
    |∑ x : J → V, ∏ i, f i x| ≤ ∏ i, c i := by
  choose α β ht hd using h
  let τ : Order J I := ⟨α,β,t,ht⟩
  apply τ.all
  intro i
  have he : τ.incident i = D i := by
    ext a
    exact (τ.mem_incident i).trans (hd a i).symm
  have hu : τ.inputs i = incoming D t i := by
    ext a
    rw [τ.mem_inputs,incoming,mem_filter]
    change β a = i ↔ _
    constructor
    · rintro rfl
      exact ⟨(hd _ _).mpr (.inr rfl),α a,(hd _ _).mpr (.inl rfl),ht a⟩
    · rintro ⟨ha,j,hj,hji⟩
      rcases (hd a i).mp ha with h₁ | h₁
      · rw [← h₁] at hji
        rcases (hd a j).mp hj with h₂ | h₂
        · exact absurd hji (not_lt.mpr (h₂ ▸ le_rfl))
        · exact absurd (h₂ ▸ hji : t (β a) < t (α a)) (ht a).not_gt
      · exact h₁
  rw [he,hu]
  exact hf _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
