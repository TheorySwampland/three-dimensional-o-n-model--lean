module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Mean

/-! The nearby sites can be chosen by any bounded-overlap
cover. The multiplicity is counted before the size of a block
is compared with the size of the entire window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)
open scoped Classical

variable {α : Type} {D : Finset α} {K L : ℝ} (W : Window D K)

def Window.Overlap (L : ℝ) : Prop :=
  ∀ i ∈ D, (((D.image W.near).filter fun B => i ∈ B).card:ℝ) ≤ L

theorem Window.count (h : W.Overlap L) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ B ∈ D.image W.near, ∑ i ∈ B, f i ≤ L * ∑ i ∈ D, f i := by
  have he : (∑ B ∈ D.image W.near, ∑ i ∈ B, f i) =
      ∑ i ∈ D, ∑ _ ∈ (D.image W.near).filter (fun B => i ∈ B), f i := by
    refine Finset.sum_comm' fun B i => ?_
    rw [Finset.mem_filter]
    refine ⟨fun hb => ⟨hb,?_⟩,fun hb => hb.1⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb.1
    exact W.first j hj hb.2
  rw [he,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (hf i)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) (q : I → ℝ) (P : α → I) (y v : I)

theorem cover (hc : ∀ i ∈ D, i ∈ W.near i) :
    (∑ i ∈ D, localRow G P y v q i (W.near i)) ≤
      ∑ B ∈ D.image W.near, pairs G q B P y v / B.card := by
  have hm (i : α) (hi : i ∈ D) := Finset.mem_image_of_mem W.near hi
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_le_sum fun B _ => ?_
  rw [pairs,Finset.sum_div]
  have hs : D.filter (fun i => W.near i = B) ⊆ B := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
    rw [← h₂]
    exact hc _ h₁
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i =>
    localRow G P y v q i B) hs (fun _ _ _ => div_nonneg
      (Finset.sum_nonneg fun _ _ => four_nonneg ..) (Nat.cast_nonneg _)))
  exact le_of_eq (Finset.sum_congr rfl fun _ hi => congrArg (localRow G P y v q _)
    (Finset.mem_filter.mp hi).2)

theorem local_rows {A : ℝ} (hA : 0 ≤ A)
    (hc : ∀ i ∈ D, i ∈ W.near i) (ho : W.Overlap L)
    (hp : ∀ B ∈ D.image W.near, pairs G q B P y v ≤
      A * B.card * diagonal G q B P y v) :
    (∑ i ∈ D, localRow G P y v q i (W.near i)) ≤ A * L * diagonal G q D P y v := by
  rw [mul_assoc]
  refine (cover W G q P y v hc).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.count ho
    (fun i => four G y v (P i) (P i) q) (fun i => four_nonneg ..)) hA)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B hB => ?_
  have h := hp B hB
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hB
  rw [div_le_iff₀ (Nat.cast_pos.mpr (W.left i hi).card_pos), mul_right_comm]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
