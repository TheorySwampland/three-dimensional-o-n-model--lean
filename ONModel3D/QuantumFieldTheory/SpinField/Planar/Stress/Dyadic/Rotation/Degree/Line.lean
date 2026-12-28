module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Block

/-! # Bounding a line of pure second differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

def convexLine (u : ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ i, i+2 ≤ L → 0 ≤ (u (i+2)-u (i+1)) - (u (i+1)-u i)

theorem convexLine.mono {u : ℕ → ℝ} {L i j : ℕ} (h : convexLine u L)
    (hi : i ≤ j) (hj : j+1 ≤ L) : u (i+1)-u i ≤ u (j+1)-u j := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih => exact (ih (by omega)).trans (sub_nonneg.mp (h j (by omega)))

theorem line_cost {u : ℕ → ℝ} {H : ℕ} {L : ℝ} (hp : 0 < H)
    (hu : ∀ i ≤ 16*H, |u i| ≤ L) (hv : convexLine u (16*H)) :
    (H:ℝ) * (∑ i ∈ range (8*H),
      |(u (H+i+2)-u (H+i+1)) - (u (H+i+1)-u (H+i))|) ≤ 4*L := by
  have h₁ : ∑ i ∈ range H, (u (i+1)-u i) ≤ ∑ _ ∈ range H, (u (H+1)-u H) := by
    apply sum_le_sum
    intro i hi
    exact hv.mono (mem_range.mp hi).le (by omega)
  rw [sum_diff, sum_const, card_range, nsmul_eq_mul] at h₁
  have h₂ : ∑ _ ∈ range H, (u (H+8*H+1)-u (H+8*H)) ≤
      ∑ i ∈ range H, (u (H+8*H+i+1)-u (H+8*H+i)) := by
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact hv.mono (by omega) (by omega)
  have ht (v : ℕ → ℝ) (j k : ℕ) :
      (∑ i ∈ range k, (v (j+i+1)-v (j+i))) = v (j+k)-v j := by
    simpa only [add_zero, add_assoc] using sum_diff (fun i => v (j+i)) k
  rw [ht, sum_const, card_range, nsmul_eq_mul] at h₂
  have he : (∑ i ∈ range (8*H),
      |(u (H+i+2)-u (H+i+1)) - (u (H+i+1)-u (H+i))|) =
      (u (H+8*H+1)-u (H+8*H)) - (u (H+1)-u H) := by
    rw [← ht (fun i => u (i+1)-u i) H (8*H)]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    exact abs_of_nonneg (hv _ (by omega))
  rw [he, mul_sub]
  linarith only [h₁,h₂, (abs_le.mp (hu 0 (by omega))).2, (abs_le.mp (hu H (by omega))).1,
    (abs_le.mp (hu (H+8*H) (by omega))).1, (abs_le.mp (hu (H+8*H+H) (by omega))).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
