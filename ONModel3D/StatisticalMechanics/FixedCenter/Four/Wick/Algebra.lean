module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Lens

/-! Linear operations on compactly supported averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset
variable {E : Type} [NormedAddCommGroup E] {L P : (E → ℝ) → ℝ}

theorem Lens.difference (p : Lens L) (q : Lens P) : Lens fun f => L f - P f where
  add hf hg := by rw [p.add hf hg, q.add hf hg]; ring
  scale c _ hf := by rw [p.scale c hf, q.scale c hf,mul_sub]
  bound := by
    obtain ⟨A,hA,h⟩ := p.bound
    obtain ⟨B,hB,k⟩ := q.bound
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro t ht f hf h₀
    rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add (h ht hf h₀) (k ht hf h₀))

theorem Lens.combine {I : Type} [Fintype I] {l : I → (E → ℝ) → ℝ}
    (c : I → ℝ) (p : ∀ i, Lens (l i)) : Lens fun f => ∑ i, c i * l i f where
  add hf hg := by simp only [fun i => (p i).add hf hg, mul_add,sum_add_distrib]
  scale r _ hf := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [(p i).scale r hf,mul_left_comm]
  bound := by
    choose C hC h using fun i => (p i).bound
    refine ⟨∑ i, |c i| * C i,sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i),?_⟩
    intro t ht f hf h₀
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun i _ => ?_
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i ht hf h₀) (abs_nonneg _)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Lens.weight {g : E → ℝ} (p : Lens L) (hg : Continuous g) :
    Lens fun f => L (fun y => f y * g y) where
  add hf hh := by simp only [add_mul]; exact p.add (hf.mul hg) (hh.mul hg)
  scale c f hf := by simp only [mul_assoc]; exact p.scale c (hf.mul hg)
  bound := by
    obtain ⟨C,hC,h⟩ := p.bound
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn hg.continuousOn
    have hM' : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
    refine ⟨M*C,mul_nonneg hM' hC,?_⟩
    intro t ht f hf h₀
    rw [← mul_assoc]
    refine h (mul_nonneg ht hM') (hf.mul hg) fun y hy => ?_
    rw [abs_mul]
    exact mul_le_mul (h₀ _ hy) (by simpa using hM y (by simpa using hy)) (abs_nonneg _) ht

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
