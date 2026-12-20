module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Allowed
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Turn
import Mathlib.Tactic.Ring

/-! Centered quadratic penalties on the coordinates outside a fixed plane,
os/vector/patch.md, lines 58–67, and continuity/last-axis.md, lines 22–34. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {b : I → ℝ}

def penalty (a j : Fin N) (b : I → ℝ) (z : I → Fin N → ℝ) (σ : I → Spin N) : ℝ :=
  -(∑ i, b i * ∑ k ∈ (Finset.univ.erase a).erase j, (bias i k σ - z i k)^2)

theorem allowed_penalty (a j : Fin N) (hb : ∀ i, 0 ≤ b i) (z : I → Fin N → ℝ) :
    Allowed a (penalty a j b z) := by
  let S := (Finset.univ.erase a).erase j
  let A (i : I) (k : Fin N) := if k ∈ S then b i else 0
  let u (i : I) (k : Fin N) := 2 * A i k * z i k
  refine ⟨u, A, ∑ i, ∑ k ∈ S, -(b i * (z i k)^2), fun i _ => ite_nonneg (hb i) le_rfl,
    fun i => by simp [A, S], fun σ => ?_⟩
  rw [penalty, linearField, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : (∑ k ∈ Finset.univ.erase a, u i k * (σ i).val k) =
      ∑ k ∈ S, u i k * (σ i).val k := by
    symm
    exact Finset.sum_subset (Finset.erase_subset _ _) fun k _ hk => by simp [u, A, hk]
  have hq : (∑ k, A i k * (bias i k σ)^2) = ∑ k ∈ S, A i k * (bias i k σ)^2 := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk => by simp [A, hk]
  rw [hl, hq, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [u, A, ite_eq_left hk, bias]
  ring

theorem fixed_penalty (a j : Fin N) (b : I → ℝ) (z : I → Fin N → ℝ) :
    Fixed a j (penalty a j b z) := by
  intro r t σ
  unfold penalty
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  refine congrArg (b i * ·) (Finset.sum_congr rfl fun k hk => ?_)
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  rw [bias, turn_other (Finset.mem_erase.mp hk').1 hkj]
  rfl

theorem penalty_add (a j : Fin N) (b b' : I → ℝ) (z : I → Fin N → ℝ) (σ : I → Spin N) :
    penalty a j (b + b') z σ = penalty a j b z σ + penalty a j b' z σ := by
  simp only [penalty, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add]

theorem penalty_eq (a j : Fin N) (z : I → Fin N → ℝ) {σ σ' : I → Spin N}
    (h : ∀ i, b i ≠ 0 → σ i = σ' i) : penalty a j b z σ = penalty a j b z σ' := by
  unfold penalty
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : b i = 0
  · simp [hi]
  simp only [bias, h i hi]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
end
