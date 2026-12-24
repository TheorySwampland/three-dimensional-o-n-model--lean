module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Weight

/-! A normalized nonnegative weight on a lattice cube of side `2n` whose
overlap with each unit translate is at least `1 - 5/n²`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

/-- The lattice cube that carries the weight. -/
def block (n : ℕ) : Finset Site := Fintype.piFinset fun _ => line n

theorem mem_block {n : ℕ} {x : Site} : x ∈ block n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 2 * n := by
  simp only [block, Fintype.mem_piFinset, line, Finset.mem_Ico, Int.lt_add_one_iff]

/-- Two points of the cube differ by at most `2n` in each coordinate. -/
theorem abs_sub_le {n : ℕ} {x y : Site} (hx : x ∈ block n) (hy : y ∈ block n) (i : Fin 3) :
    |(y - x) i| ≤ 2 * n := by
  have h₁ := mem_block.mp hx i
  have h₂ := mem_block.mp hy i
  rw [Pi.sub_apply, abs_le]
  omega

/-- The properties used in the local averages. -/
structure IsWeight (n : ℕ) (a : Site → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  support : ∀ x, x ∉ block n → a x = 0
  mass : ∑ x ∈ block n, a x ^ 2 = 1
  overlap : ∀ i, 1 - 5 / (n : ℝ) ^ 2 ≤ ∑ x ∈ block n, a x * a (x + Pi.single i 1)

theorem exists_weight {n : ℕ} (hn : 1 ≤ n) : ∃ a : Site → ℝ, IsWeight n a := by
  obtain ⟨b, h₀, hs, hb, ho⟩ := exists_line hn
  refine ⟨fun x => ∏ i, b (x i), fun x => Finset.prod_nonneg fun i _ => h₀ _, fun x hx => ?_,
    ?_, fun i => ?_⟩
  · simp only [block, Fintype.mem_piFinset, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hs _ hi)
  · simp only [← Finset.prod_pow]
    rw [block, ← Finset.prod_univ_sum (fun _ => line n) fun _ t => b t ^ 2]
    simp [hb]
  · simp only [← Finset.prod_mul_distrib, Pi.add_apply]
    rw [block, ← Finset.prod_univ_sum (fun _ => line n)
      fun j t => b t * b (t + (Pi.single i 1 : Site) j)]
    rw [Fintype.prod_eq_single i fun j hj => ?_]
    · simpa only [Pi.single_eq_same] using ho
    · simpa only [Pi.single_eq_of_ne hj, add_zero, ← sq] using hb

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
