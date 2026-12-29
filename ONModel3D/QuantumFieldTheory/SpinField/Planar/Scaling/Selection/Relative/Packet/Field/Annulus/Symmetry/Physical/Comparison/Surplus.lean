module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Limit

/-! Compare only pairs that appear in the given two words. The original
spin table can take arbitrary values on unused diagonal entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Comparison

open Collision Stable
open Collision.Group.Word (Bound loss)
open Collision.Removal (mark mark_map)

variable {I J : Type} {F : Data (I ⊕ J)} {C a : ℝ} {A B : List I} {P N : List J}

structure Bounds (F : Data (I ⊕ J)) (A B : List I) (P N : List J) (C a : ℝ) : Prop where
  inside : ∀ i ∈ A, ∀ j ∈ B, (F [.inl i] [.inl j]).re ≤ C
  outside : ∀ i ∈ P++N, ∀ j ∈ P++N, i ≠ j → (F [.inr i] [.inr j]).re ≤ C
  forward : ∀ i ∈ A++B, ∀ j ∈ P++N, (F [.inl i] [.inr j]).re ≤ C*a
  backward : ∀ i ∈ P++N, ∀ j ∈ A++B, (F [.inr i] [.inl j]).re ≤ C*a

theorem Bounds.exchange (hb : Bounds F A B P N C a) : Bounds F A B N P C a := by
  have hs : N++P ⊆ P++N := List.perm_append_comm.subset
  exact ⟨hb.inside,fun i hi j hj => hb.outside i (hs hi) j (hs hj),
    fun i hi j hj => hb.forward i hi j (hs hj),
    fun i hi j hj => hb.backward i (hs hi) j hj⟩

def price (C : ℝ) (m : ℕ) : ℝ := m.factorial * C^m

theorem price_nonneg (hC : 0 ≤ C) (m : ℕ) : 0 ≤ price C m := by
  unfold price
  positivity

theorem surplus (hF : Result F) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1)
    (hd : (P++N).Nodup) (hb : Bounds F A B P N C a) {A' : List I} {N' : List J}
    (hA : A' ⊆ A) (hN : N' ⊆ N) {k : ℕ} (he : B.length = A'.length + k) :
    (F (A'.map Sum.inl ++ P.map Sum.inr) (B.map Sum.inl ++ N'.map Sum.inr)).re ≤
      price C (A'.length+P.length) * a^k := by
  let r : I ⊕ J → ℝ := Sum.elim (fun _ => C/a) (fun _ => C)
  let s : I ⊕ J → ℝ := Sum.elim (fun _ => a) (fun _ => 1)
  have hr : 0 ≤ r := by rintro (i|j); exact div_nonneg hC ha.le; exact hC
  have hs : 0 ≤ s := by rintro (i|j); exact ha.le; exact zero_le_one
  rw [← hF.norm_eq]
  refine (hF.weighted_bound _ _ r s hr hs ?_).trans_eq ?_
  · intro x hx y hy
    rcases List.mem_append.mp hx with hi|hi <;> rcases List.mem_append.mp hy with hj|hj
    · obtain ⟨i,hᵢ,rfl⟩ := List.mem_map.mp hi
      obtain ⟨j,hⱼ,rfl⟩ := List.mem_map.mp hj
      exact (hb.inside i (hA hᵢ) j hⱼ).trans_eq (div_mul_cancel₀ C ha.ne').symm
    · obtain ⟨i,hᵢ,rfl⟩ := List.mem_map.mp hi
      obtain ⟨j,hⱼ,rfl⟩ := List.mem_map.mp hj
      have ht := mul_le_of_le_one_right hC ha'
      exact (hb.forward i (List.mem_append_left _ (hA hᵢ)) j
        (List.mem_append_right _ (hN hⱼ))).trans
        (ht.trans (((le_div_iff₀ ha).mpr ht).trans_eq (mul_one _).symm))
    · obtain ⟨i,hᵢ,rfl⟩ := List.mem_map.mp hi
      obtain ⟨j,hⱼ,rfl⟩ := List.mem_map.mp hj
      exact hb.backward i (List.mem_append_left _ hᵢ) j (List.mem_append_right _ hⱼ)
    · obtain ⟨i,hᵢ,rfl⟩ := List.mem_map.mp hi
      obtain ⟨j,hⱼ,rfl⟩ := List.mem_map.mp hj
      exact (hb.outside i (List.mem_append_left _ hᵢ) j (List.mem_append_right _ (hN hⱼ))
        ((List.nodup_append.mp hd).2.2 i hᵢ j (hN hⱼ))).trans_eq (mul_one _).symm
  simp only [price,List.length_append,List.length_map,List.map_append,List.map_map,
    Function.comp_def,r,s,Sum.elim_inl,Sum.elim_inr,List.map_const',List.prod_append,
    List.prod_replicate,one_pow,mul_one,he,pow_add,div_pow]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Comparison
end
