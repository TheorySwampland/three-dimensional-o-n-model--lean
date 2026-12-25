module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Scatter

/-! With the charges of `Charge.lean` no component is a union of closed paths, because every
closed path has charge zero, non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {nx : V → Option V} {q : ℕ} {ρ : ℝ} {z : V → Fin 3 → ℤ}

/-- The sets which are closed under the permutation have charge zero. -/
def Neutral (nx : V → Option V) (c : V → ZMod q) : Prop :=
  ∀ A : Finset V, (∀ i ∈ A, ∃ j ∈ A, nx i = some j) → ∑ i ∈ A, c i = 0

omit [Fintype V] in
theorem inner_le_one (A : Finset V) (i : V) : inner nx A i ≤ 1 := by
  rw [inner]
  rcases nx i with _ | j
  · exact zero_le_one
  · dsimp only; split_ifs <;> simp

theorem good_of_neutral (hq : 3 ≤ q) {p : ZMod q} (hp : p ≠ 0) (hz : Function.Injective z)
    (h : Neutral nx (charge p (dist ρ z))) : Good ρ nx z := by
  refine ⟨hz, fun k hk i => ?_⟩
  by_contra hn
  have h1 : ∀ j ∈ part (dist ρ z) k i, inner nx (part (dist ρ z) k i) j = 1 := by
    have h2 : degree nx (part (dist ρ z) k i) ≤ ∑ _j ∈ part (dist ρ z) k i, 1 :=
      sum_le_sum fun j _ => inner_le_one _ j
    have h3 : ∑ j ∈ part (dist ρ z) k i, inner nx (part (dist ρ z) k i) j =
        ∑ _j ∈ part (dist ρ z) k i, 1 := le_antisymm h2 (by
      rw [← degree, sum_const, smul_eq_mul, mul_one]; omega)
    exact (sum_eq_sum_iff_of_le fun j _ => inner_le_one _ j).mp h3
  refine load_charge hq hp (dist ρ z) hk i ?_
  have h4 : load (stage (dist ρ z) k) (charge p (dist ρ z)) i =
      ∑ j ∈ part (dist ρ z) k i, charge p (dist ρ z) j := by
    rw [load, part]
  rw [h4]
  refine h _ fun j hj => ?_
  have h5 := h1 j hj
  rw [inner] at h5
  rcases h6 : nx j with _ | l
  · rw [h6] at h5; exact absurd h5 zero_ne_one
  · rw [h6] at h5
    dsimp only at h5
    by_cases hl : l ∈ part (dist ρ z) k i
    · exact ⟨l, hl, rfl⟩
    · rw [ite_eq_right hl] at h5; exact absurd h5 zero_ne_one

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
