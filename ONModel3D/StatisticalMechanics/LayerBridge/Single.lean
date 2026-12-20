module

public import ONModel3D.StatisticalMechanics.LayerBridge.Reading
public import ONModel3D.StatisticalMechanics.Lateral.Array

/-! One grid on the central bond plane, ising-ii/lateral.md,
lines 57–79. All insertions have the same coefficient, and their
total cost is exactly the grid size times the single-block cost. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Lateral Prism

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B J S : Finset Site}

theorem single_array (hβ : 0 ≤ β) (_hB : ∀ x ∈ B, x k = 0) (hJ : ∀ x ∈ J, x k = 0)
    (h : ∀ x ∈ J, move x S ⊆ B)
    (hd : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (move x S) (move y S))
    (a d : C(Pattern N S, ℝ)) (t : ℝ) (s : ℤ) (m : ℕ) (hs : s ≤ 0) (hm : 0 < s + m) :
    ∃ (U : ℤ → C(Pattern N B × Pattern N B, ℝ)) (c : ℤ → ℝ),
      (∀ l ∈ Finset.range m, BoundedStep (spin N B hβ) (U (s+l)) (c (s+l))) ∧
      product k B U s m = factors J (probe β k a d) (fun _ => t) ∧
      (∑ l ∈ Finset.range m, c (s+l)) = (J.card : ℝ) * (penalty β a d * t^2) := by
  have hf : ∀ x ∈ J, move (foot k x) S ⊆ B := by
    intro x hx
    simpa [foot, hJ x hx] using h x hx
  have hi : ∀ x ∈ J, s ≤ x k ∧ x k < s + m := by
    intro x hx
    rw [hJ x hx]
    exact ⟨hs, hm⟩
  let u := blocks hf a d (fun _ => t)
  refine ⟨array k J u β, charge k J u β,
    fun l _ => array_step hf a d _ hβ hd (s+l),
    array_product hf a d _ β s m hi, ?_⟩
  unfold u
  rw [array_charge hf a d _ β s m hi, Finset.sum_const, nsmul_eq_mul, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
