module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight.Base

/-! The denominator of auxiliary dipoles, large-charge/tensorhardy.md (10). A new dipole
is exchanged with the previous ones. Every other term contains two lonely legs at two
different centres twice, which gains a factor `L`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight

open Leg

universe u v

variable {I : Type u} {O : Type v} [DecidableEq I] [DecidableEq O]
  {F : Multiset (Leg I O) → Multiset (Leg I O) → ℝ}
  {A D B : I → ℝ} {w : O → ℝ} {n c : ℕ} {K L : ℝ} {s : Finset (I ⊕ O)}

/-- The positive legs of the dipoles, which are the fixed ones where `σ` holds. -/
def posi (σ : I → Bool) (i : I) : Leg I O := bif σ i then fix i else aux i

def nega (σ : I → Bool) (i : I) : Leg I O := bif σ i then aux i else fix i

theorem count_dipole (σ : I → Bool) (S : Finset I) (k : I) :
    (S.val.map (posi (O := O) σ)).count (fix k) = (if k ∈ S ∧ σ k = true then 1 else 0) ∧
    (S.val.map (posi (O := O) σ)).count (aux k) = (if k ∈ S ∧ σ k = false then 1 else 0) ∧
    (S.val.map (nega (O := O) σ)).count (fix k) = (if k ∈ S ∧ σ k = false then 1 else 0) ∧
    (S.val.map (nega (O := O) σ)).count (aux k) = (if k ∈ S ∧ σ k = true then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    rw [Finset.insert_val_of_notMem ha]
    simp only [Multiset.map_cons,Multiset.count_cons,h₁,h₂,h₃,h₄,posi,nega]
    by_cases hk : k = a
    · subst hk
      cases hσ : σ k <;> simp [ha]
    · cases hσ : σ a <;> simp [hk]

theorem count_dipole_free (σ : I → Bool) (S : Finset I) (o : O) :
    (S.val.map (posi σ)).count (free o) = 0 ∧ (S.val.map (nega σ)).count (free o) = 0 := by
  constructor <;> refine Multiset.count_eq_zero.mpr fun h => ?_ <;>
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h
  · cases hσ : σ i <;> simp [posi,hσ] at hi
  · cases hσ : σ i <;> simp [nega,hσ] at hi

omit [DecidableEq I] [DecidableEq O] in
@[simp] theorem centre_posi (σ : I → Bool) (i : I) : centre (posi (O := O) σ i) = .inl i := by
  cases hσ : σ i <;> simp [posi,hσ,centre]

omit [DecidableEq I] [DecidableEq O] in
@[simp] theorem centre_nega (σ : I → Bool) (i : I) : centre (nega (O := O) σ i) = .inl i := by
  cases hσ : σ i <;> simp [nega,hσ,centre]

/-- The weight of a family of dipoles is the product of their heights. -/
theorem weight_dipole (hA : ∀ i, 0 ≤ A i) (σ : I → Bool) (S : Finset I) (hS : ∀ i ∈ S, .inl i ∈ s) :
    weight assisted A D B w s (S.val.map (posi σ)+S.val.map (nega σ)) = ∏ i ∈ S, A i := by
  have hs : S.map ⟨Sum.inl,Sum.inl_injective⟩ ⊆ s := fun z hz => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    exact hS i hi
  rw [weight,← Finset.prod_subset hs,Finset.prod_map]
  · refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂,h₃,h₄⟩ := count_dipole (O := O) σ S i
    cases hσ : σ i <;>
      simp [factor,h₁,h₂,h₃,h₄,hi,hσ,assisted,ordinary,Real.sq_sqrt (hA i)]
  · intro z _ hz
    cases z with
    | inl i =>
      have hi : i ∉ S := fun hi => hz (Finset.mem_map_of_mem _ hi)
      obtain ⟨h₁,h₂,h₃,h₄⟩ := count_dipole (O := O) σ S i
      simp [factor,h₁,h₂,h₃,h₄,hi,assisted,ordinary]
    | inr o =>
      obtain ⟨h₁,h₂⟩ := count_dipole_free σ S o
      simp [factor,h₁,h₂]

/-- Two dipoles are broken, one leg of each is left. -/
theorem weight_broken (σ : I → Bool) (S : Finset I) {i j : I} (hij : i ≠ j) (hi : i ∉ S)
    (hj : j ∉ S) (hsi : .inl i ∈ s) (hsj : .inl j ∈ s) :
    weight assisted A D B w s (posi σ i::ₘS.val.map (posi σ)+nega σ j::ₘS.val.map (nega σ)) =
      D i * D j * weight assisted A D B w s (S.val.map (posi σ)+S.val.map (nega σ)) := by
  rw [← prod_mark hsi (D i),← prod_mark hsj (D j),weight,weight,← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z with
  | inl k =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := count_dipole (O := O) σ S k
    by_cases hki : k = i
    · subst hki
      cases hσ : σ k <;> cases hτ : σ j <;>
        simp [factor,h₁,h₂,h₃,h₄,posi,nega,hσ,hτ,hi,hij,assisted,ordinary]
    by_cases hkj : k = j
    · subst hkj
      cases hσ : σ k <;> cases hτ : σ i <;>
        simp [factor,h₁,h₂,h₃,h₄,posi,nega,hσ,hτ,hj,hki,assisted,ordinary]
    · cases hσ : σ i <;> cases hτ : σ j <;>
        simp [factor,posi,nega,hσ,hτ,hki,hkj]
  | inr o =>
    cases hσ : σ i <;> cases hτ : σ j <;> simp [factor,posi,nega,hσ,hτ]

theorem table_dipole (σ : I → Bool) (S : Finset I) {i j : I} (hij : i ≠ j) (hi : i ∉ S)
    (hj : j ∉ S) :
    Table (O := O) (posi σ i::ₘS.val.map (posi σ)) (nega σ j::ₘS.val.map (nega σ)) ∧
    ∀ k, (posi (O := O) σ i::ₘS.val.map (posi σ)).count (fix k) +
      (nega (O := O) σ j::ₘS.val.map (nega σ)).count (fix k) ≤ 1 := by
  have key (k : I) : ((nega (O := O) σ j::ₘS.val.map (nega σ)).count (fix k) = 0 ∧
      (posi (O := O) σ i::ₘS.val.map (posi σ)).count (aux k) = 0 ∨
      (posi (O := O) σ i::ₘS.val.map (posi σ)).count (fix k) = 0 ∧
      (nega (O := O) σ j::ₘS.val.map (nega σ)).count (aux k) = 0) ∧
      (posi (O := O) σ i::ₘS.val.map (posi σ)).count (fix k) +
      (nega (O := O) σ j::ₘS.val.map (nega σ)).count (fix k) ≤ 1 := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := count_dipole (O := O) σ S k
    by_cases hki : k = i
    · subst hki
      cases hσ : σ k <;> cases hτ : σ j <;>
        simp [h₁,h₂,h₃,h₄,posi,nega,hσ,hτ,hi,hij]
    by_cases hkj : k = j
    · subst hkj
      cases hσ : σ k <;> cases hτ : σ i <;>
        simp [h₁,h₂,h₃,h₄,posi,nega,hσ,hτ,hj,hki]
    · cases hσ : σ i <;> cases hτ : σ j <;> cases hυ : σ k <;> by_cases hk : k ∈ S <;>
        simp [h₁,h₂,h₃,h₄,posi,nega,hσ,hτ,hυ,hki,hkj,hk]
  refine ⟨⟨fun k => (key k).1,fun k => (key k).2.trans (by omega),fun o => ?_⟩,
    fun k => (key k).2⟩
  obtain ⟨h₁,h₂⟩ := count_dipole_free σ S o
  cases hσ : σ i <;> simp [posi,hσ,h₁]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Weight
end
