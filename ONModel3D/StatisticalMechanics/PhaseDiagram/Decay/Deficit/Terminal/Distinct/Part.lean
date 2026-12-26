module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Leibniz

/-! The tensor decomposition for a subset of slots together with one linear factor per remaining slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset

variable {J : Type} [Fintype J] [DecidableEq J]

/-- One group for the Appell reading, and one singleton for each removed slot. -/
def arity (S : Finset J) : Option ↥(Sᶜ) → ℕ
  | none => #S
  | some _ => 1

def position (S : Finset J) : (Σ i, Fin (arity S i)) → J
  | ⟨none,a⟩ => (S.equivFin.symm a).val
  | ⟨some i,_⟩ => i.val

def separate (S : Finset J) : (Σ i, Fin (arity S i)) ≃ J :=
  Equiv.ofBijective (position S) (by
    constructor
    · rintro ⟨_ | i,a⟩ ⟨_ | j,b⟩ h
      · exact congrArg (fun a => Sigma.mk (β := fun i => Fin (arity S i)) none a)
          (S.equivFin.symm.injective (Subtype.ext h))
      · have he : (S.equivFin.symm a).val = j.val := h
        exact False.elim (mem_compl.mp j.property (he ▸ (S.equivFin.symm a).property))
      · have he : i.val = (S.equivFin.symm b).val := h
        exact False.elim (mem_compl.mp i.property (he.symm ▸ (S.equivFin.symm b).property))
      · obtain rfl : i = j := Subtype.ext h
        have he : a = b := Subsingleton.elim (α := Fin 1) a b
        rw [he]
    · intro a
      by_cases ha : a ∈ S
      · exact ⟨⟨none,S.equivFin ⟨a,ha⟩⟩,by simp [position]⟩
      · exact ⟨⟨some ⟨a,mem_compl.mpr ha⟩,(0 : Fin 1)⟩,rfl⟩)

def groups (S : Finset J) (F : (Fin #S → Site) → ℝ) (G : (Fin 1 → Site) → ℝ) :
    ∀ i, (Fin (arity S i) → Site) → ℝ
  | none => F
  | some _ => G

def select (S : Finset J) (x : J → Site) (i : Fin #S) : Site := x (S.equivFin.symm i)

theorem tensor_groups (S : Finset J) (F : (Fin #S → Site) → ℝ) (G : (Fin 1 → Site) → ℝ) :
    tensor (separate S) (groups S F G) =
      fun x => F (select S x) * ∏ i ∈ Sᶜ, G fun _ => x i := by
  funext x
  rw [tensor,Fintype.prod_option,← prod_coe_sort Sᶜ (fun i => G fun _ => x i)]
  rfl

theorem groups_bound (S : Finset J) {F : (Fin #S → Site) → ℝ} {G : (Fin 1 → Site) → ℝ}
    {X : Finset Site} {r : ℕ} {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hF : Available X r t (a^#S) F) (hG : Available X r t a G) :
    rect (fun _ => X) (diff r fun x => F (select S x) * ∏ i ∈ Sᶜ, G fun _ => x i) ≤
      (((Fintype.card J:ℝ)+1)*t)^r * a^(Fintype.card J) := by
  rw [← tensor_groups]
  let C (i) := a ^ arity S i
  have h (i) : Available X r t (C i) (groups S F G i) := by
    cases i with
    | none => exact hF
    | some i =>
      change Available X r t (a^1) G
      rw [pow_one]
      exact hG
  refine (leibniz (separate S) ht (groups S F G) C (fun _ => pow_nonneg ha _) h).trans ?_
  have h₁ : ∏ i, C i = a^(Fintype.card J) := by
    rw [Fintype.prod_option]
    simp only [C,arity,pow_one,prod_const,card_univ,Fintype.card_coe,← pow_add,
      card_add_card_compl]
  rw [h₁,Fintype.card_option,Fintype.card_coe,Nat.cast_add,Nat.cast_one]
  have hc : (#(Sᶜ):ℝ) ≤ Fintype.card J := by exact_mod_cast card_le_univ (Sᶜ)
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
