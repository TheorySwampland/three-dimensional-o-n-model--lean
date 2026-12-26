module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Delta

/-! Lower-order cumulant bounds give crude square bounds on the corresponding
shifted means. They suffice for contractions with a small operator direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset Table.Partition

variable {Ω V I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    [Fintype V] {E H : (Ω → ℝ) → ℝ} {Q : V → Ω → ℝ} {u : V → ℝ}

theorem delta_size [Nonempty I] (e : I ≃ J) :
    size (delta (J := J) E H Q u) = size (delta (J := I) E H Q u) := by
  rw [← size_equiv (e.symm.arrowCongr (Equiv.refl V)) (delta (J := I) E H Q u)]
  exact congrArg size (funext fun x => (delta_equiv e x).symm)

theorem read_size (e : I ≃ J) :
    size (read (J := J) E H Q u) = size (read (J := I) E H Q u) := by
  rw [← size_equiv (e.symm.arrowCongr (Equiv.refl V)) (read (J := I) E H Q u)]
  exact congrArg size (funext fun x => (read_equiv e x).symm)

theorem read_le (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1)
    {r : ℕ} (hr : 3 ≤ r) (h₃ : Fintype.card J ≤ 3)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card J → size (delta (J := Fin k) E H Q u) ≤ r) :
    size (read (J := J) E H Q u) ≤ (r:ℝ)^6 := by
  let K : Family J V := fun _ => delta E H Q u
  have he : (fun x : ↥(univ : Finset J) → V => expo (K.at x) univ) =
      read E H Q u := by
    funext x
    let e : J ≃ ↥(univ : Finset J) := (Equiv.subtypeUnivEquiv mem_univ).symm
    rw [← read_equiv e x,read_all hH hone]
    refine expo_congr fun B hB hb => ?_
    rw [Family.at_apply _ x hB,cumulants_apply hb]
    rfl
  have hr' : (3:ℝ) ≤ r := by exact_mod_cast hr
  have h₀ (A : Finset J) (ha : A.Nonempty) : size (K A) ≤ ∏ _i ∈ A, (r:ℝ) := by
    have ha' := card_pos.mpr ha
    have : Nonempty (Fin #A) := ⟨⟨0,ha'⟩⟩
    rw [prod_const]
    unfold K
    rw [delta_size A.equivFin.symm]
    exact (h #A ha' (card_le_univ _)).trans (le_self_pow₀ (by linarith) (by omega))
  rw [read_size (Equiv.subtypeUnivEquiv (α := J) mem_univ),← he]
  refine (Family.size_expo _ K).trans ((expo_le (w := fun _ => (r:ℝ))
    fun A _ ha => ⟨size_nonneg _,h₀ A ha⟩).trans ?_)
  rw [prod_const,card_univ]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (h₃.trans hr) : (Fintype.card J:ℝ) ≤ r) _) (by positivity :
      (0:ℝ) ≤ (r:ℝ)^Fintype.card J)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

omit [Fintype V] in
theorem other_card {i : J} {A : Finset J} (ha : A ∈ others i) :
    1 ≤ #(insert i A) ∧ #(insert i A) < Fintype.card J ∧
      1 ≤ #(insert i A)ᶜ ∧ #(insert i A)ᶜ < Fintype.card J := by
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  have hs := mem_powerset.mp ha
  have hc := card_lt_card (show A ⊂ univ.erase i from ⟨hs,fun h => hne (Subset.antisymm hs h)⟩)
  rw [card_erase_of_mem (mem_univ _),card_univ] at hc
  have h₁ := card_add_card_compl (insert i A)
  rw [card_insert_of_notMem (fun h => notMem_erase _ _ (hs h))] at h₁ ⊢
  omega

theorem other_cost {i : J} {A : Finset J} (ha : A ∈ others i)
    (hH : LinearOn H Q) (hone : H (fun _ => 1) = 1) {r : ℕ} (hr : 3 ≤ r)
    (h₃ : Fintype.card J ≤ 3)
    (h : ∀ k : ℕ, 1 ≤ k → k < Fintype.card J → size (delta (J := Fin k) E H Q u) ≤ r) :
    size (delta (J := ↥(insert i A)) E H Q u) *
      size (read (J := ↥(insert i A)ᶜ) E H Q u) ≤ (r:ℝ)^7 := by
  obtain ⟨h₁,h₂,h₄,h₅⟩ := other_card ha
  let C := insert i A
  have : Nonempty (Fin #C) := ⟨⟨0,h₁⟩⟩
  have hv : size (delta (J := ↥C) E H Q u) ≤ r :=
    (delta_size C.equivFin.symm).trans_le (h #C h₁ h₂)
  have ht : size (read (J := ↥Cᶜ) E H Q u) ≤ (r:ℝ)^6 := by
    apply read_le hH hone hr (by rw [Fintype.card_coe]; exact h₅.le.trans h₃)
    intro k hk hk'
    rw [Fintype.card_coe] at hk'
    exact h k hk (hk'.trans_lt h₅)
  exact (mul_le_mul hv ht (size_nonneg _) (Nat.cast_nonneg _)).trans_eq (pow_succ' _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
