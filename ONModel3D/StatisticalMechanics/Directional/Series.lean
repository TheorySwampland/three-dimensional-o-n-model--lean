module

public import ONModel3D.StatisticalMechanics.Directional.Perturb
public import ONModel3D.StatisticalMechanics.Directional.Operator

/-! Summing the weighted bounds for the paths and testing against the
constant one, ising-ii/random.md, lines 53–58 and 110. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {ι κ : Type} [Fintype ι]

theorem weighted_sum_sq_le (s : Finset κ) (p : ι → ℝ) (f : κ → ι → ℝ) (b : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hf : ∀ j ∈ s, (∑ i, p i * (f j i)^2) ≤ (b j)^2) :
    (∑ i, p i * (∑ j ∈ s, f j i)^2) ≤ (∑ j ∈ s, b j)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hs (k) (hk : k ∈ s) : 0 ≤ b k := hb k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert hj]
    exact weighted_add_sq_le p (f j) (fun i => ∑ k ∈ s, f k i) hp
      (hb j (Finset.mem_insert_self _ _)) (Finset.sum_nonneg hs)
      (hf j (Finset.mem_insert_self _ _)) (ih hs fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem weighted_mean_le (p f : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {b : ℝ} (hb : 0 ≤ b) (hf : (∑ i, p i * (f i)^2) ≤ b^2) :
    (∑ i, p i * f i) ≤ b := by
  simpa using operator_le (fun _ : Unit => 1) p (fun _ _ => 1) f
    (fun _ => zero_le_one) hp (by simp) zero_le_one hb (by simp [hp1]) hf

end QFTModel.ONModel3D.StatisticalMechanics.Directional
