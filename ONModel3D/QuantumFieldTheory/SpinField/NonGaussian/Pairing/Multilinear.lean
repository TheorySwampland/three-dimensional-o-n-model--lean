module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Sum

/-! Every slot occurs exactly once in each contraction. Consequently
pairing with an arbitrary bilinear form gives a multilinear map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Finset Function

variable {ι E : Type} [LinearOrder ι] [AddCommGroup E] [Module ℝ E]
  (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)

private def contraction (s : Finset ι) (f : ι → E) : ℝ :=
  pairSum (fun i j => B (f i) (f j)) s

private theorem contraction_update (f : ι → E) {s : Finset ι} {k : ι}
    (hk : k ∉ s) (x : E) : contraction B s (update f k x) = contraction B s f := by
  refine pairSum_congr _ fun i hi j hj => ?_
  rw [update_of_ne (show i ≠ k from fun h => hk (h ▸ hi)),
    update_of_ne (show j ≠ k from fun h => hk (h ▸ hj))]

private theorem contraction_step (f : ι → E) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (hmin : ∀ j ∈ s, i ≤ j) :
    contraction B s f = ∑ j ∈ s.erase i, B (f i) (f j) * contraction B ((s.erase i).erase j) f :=
  pairSum_step _ hi hmin

private theorem contraction_linear (f : ι → E) (k : ι) (x y : E) (r t : ℝ)
    (s : Finset ι) (hk : k ∈ s) :
    contraction B s (update f k (r • x + t • y)) =
      r * contraction B s (update f k x) + t * contraction B s (update f k y) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := ⟨k,hk⟩
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    rw [contraction_step B _ hi s.min'_le,contraction_step B _ hi s.min'_le,
      contraction_step B _ hi s.min'_le,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp hj).1
    by_cases hik : i = k
    · subst k
      have hout : i ∉ (s.erase i).erase j := by simp
      simp only [contraction_update B f hout,update_self,update_of_ne hji,map_add,map_smul,
        LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      ring
    by_cases hjk : j = k
    · subst k
      have hout : j ∉ (s.erase i).erase j := notMem_erase _ _
      simp only [contraction_update B f hout,update_self,update_of_ne hik,map_add,map_smul,
        smul_eq_mul]
      ring
    have hmem := mem_erase.mpr ⟨Ne.symm hjk,mem_erase.mpr ⟨Ne.symm hik,hk⟩⟩
    rw [ih _ (erase_pair_ssubset hi j) hmem]
    simp only [update_of_ne hik,update_of_ne hjk]
    ring

/-- A contraction in the original order of the argument list. -/
def pairingForm (n : ℕ) : (Fin n → E) →ₘₗ[ℝ] ℝ where
  toFun := fun f => pairSum (fun i j => B (f i) (f j)) univ
  map_update_add' := by
    let d₀ : DecidableEq (Fin n) := inferInstance
    intro d f k x y
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    simpa only [contraction,one_smul,one_mul] using! contraction_linear B f k x y 1 1 univ (mem_univ k)
  map_update_smul' := by
    let d₀ : DecidableEq (Fin n) := inferInstance
    intro d f k r x
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    simpa only [contraction,zero_smul,add_zero,zero_mul,smul_eq_mul,RingHom.id_apply] using!
      contraction_linear B f k x x r 0 univ (mem_univ k)

theorem pairingForm_apply {n : ℕ} (f : Fin n → E) :
    pairingForm B n f = pairSum (fun i j => B (f i) (f j)) univ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
