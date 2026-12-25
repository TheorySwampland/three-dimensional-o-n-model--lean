module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Line

/-! Choosing a single spacing for the quadratic extrapolation nodes, avoiding the projected
positions of all the other representatives, deficit-mirror.md, L5. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

/-- Integer coordinates of the nodes in Table.Smooth. -/
def step (q j : ℕ) : ℤ := q * ((j:ℤ) + 1)^2

theorem step_cast (q j : ℕ) : (step q j : ℝ) = Table.Smooth.node q j := by
  simp [step, Table.Smooth.node]

theorem step_bounds {K j : ℕ} (q : ℕ) (hj : j < K) :
    (q:ℤ) ≤ step q j ∧ step q j ≤ (q:ℤ) * K^2 := by
  have h₁ : (1:ℤ) ≤ j + 1 := by omega
  exact ⟨le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁), by
    unfold step
    gcongr
    omega⟩

/-- At spacing `2v` at most one parameter falls in a bad interval, even for the first node. -/
theorem bad_unique {u a : ℤ} (ha : a ≠ 0) {v j t t' : ℕ}
    (h : |u + a * step (2 * v * t) j| < (v:ℤ))
    (h' : |u + a * step (2 * v * t') j| < (v:ℤ)) : t = t' := by
  by_contra ht
  have ht' : (t:ℤ) - t' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ht)
  have he : (u + a * step (2 * v * t) j) - (u + a * step (2 * v * t') j) =
      2 * (v:ℤ) * (a * ((j:ℤ) + 1)^2 * ((t:ℤ) - t')) := by
    unfold step
    push_cast
    ring
  have h₁ := abs_sub (u + a * step (2 * v * t) j) (u + a * step (2 * v * t') j)
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (v:ℤ))] at h₁
  have h₂ : 1 ≤ |a * ((j:ℤ) + 1)^2 * ((t:ℤ) - t')| :=
    Int.one_le_abs (mul_ne_zero (mul_ne_zero ha (by positivity)) ht')
  exact absurd ((le_mul_of_one_le_right (by positivity) h₂).trans h₁) (by omega)

/-- One integer parameter avoids any prescribed finite list of bad projections. The size of
the list is multiplied by the number of nodes, not by the length of the forbidden intervals. -/
theorem exists_spacing {ι : Type*} (B : Finset ι) (u a : ι → ℤ) (ha : ∀ i ∈ B, a i ≠ 0)
    {v : ℕ} (hv : 0 < v) (K : ℕ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 * v * (#B * K + 1) ∧ ∀ i ∈ B, ∀ j ∈ range K,
      (v:ℤ) ≤ |u i + a i * step q j| := by
  classical
  let T := Icc 1 (#B * K + 1)
  let bad := fun ij : ι × ℕ => T.filter fun t =>
    |u ij.1 + a ij.1 * step (2 * v * t) ij.2| < (v:ℤ)
  have h₁ : #((B ×ˢ range K).biUnion bad) < #T := by
    refine card_biUnion_le.trans_lt ((sum_le_card_nsmul _ _ 1 fun ij hij => ?_).trans_lt ?_)
    · exact card_le_one.2 fun _ ht _ ht' => bad_unique (ha _ (mem_product.1 hij).1)
        (mem_filter.1 ht).2 (mem_filter.1 ht').2
    · simp [T, Nat.card_Icc]
  obtain ⟨t, ht, h⟩ := exists_mem_notMem_of_card_lt_card h₁
  obtain ⟨ht₁, ht₂⟩ := mem_Icc.1 ht
  refine ⟨2 * v * t, by positivity, Nat.mul_le_mul_left _ ht₂, fun i hi j hj => ?_⟩
  exact le_of_not_gt fun h' => h (mem_biUnion.2
    ⟨(i,j), mem_product.2 ⟨hi, hj⟩, mem_filter.2 ⟨ht, h'⟩⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
