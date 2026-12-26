module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction

/-! Compare two finite bridges until the first jump on an additional
edge. Its continuation pays the full-graph response at the initial
radii. The comparison uses the vacuum ratio only on the prefix. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge NonGaussian.Bridge.Sector

variable {I E L : Type} [Fintype I] [Fintype E] [Fintype L] [DecidableEq I]
    (g : Graph I E) (h : Graph I L)

section Many

variable {J : Type} [Fintype J] (v : I → J → ℝ) (next : I → J → I) (b : I)

/-- Stop at a direct terminal pairing or at the first extra jump. -/
private def terminal (a : I) : ℝ :=
  (if a = b then 1 else 0) + ∑ j, v a j * response h 1 (next a j) b

private theorem stop_le
    (hv : ∀ i j, 0 ≤ v i j)
    (hvac : ∀ r, 0 ≤ r → r ≤ 1 → vacuum h r * vacuum g 1 ≤ vacuum g r * vacuum h 1)
    {q : I → ℝ} (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) :
    ((if a = b then ∫ t in (0:ℝ)..q a, vacuum h (Function.update q a t) else 0) +
       ∑ j, v a j * ∫ t in (0:ℝ)..q a, source h (Function.update q a t) (next a j) b) *
         vacuum g 1 ≤
      (∫ t in (0:ℝ)..q a, vacuum g (Function.update q a t) * terminal h v next b a) *
        vacuum h 1 := by
  have hu := continuous_section q a
  have hv₁ := (continuous_vacuum h).comp hu
  have hv₂ := (continuous_vacuum g).comp hu
  have h₁ : (∫ t in (0:ℝ)..q a, vacuum h (Function.update q a t)) * vacuum g 1 ≤
      (∫ t in (0:ℝ)..q a, vacuum g (Function.update q a t)) * vacuum h 1 := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_mono_on (show 0 ≤ q a from hq a)
      ((hv₁.mul continuous_const).intervalIntegrable _ _)
      ((hv₂.mul continuous_const).intervalIntegrable _ _)
      (fun t ht => hvac _ (update_nonneg hq a ht.1) ((update_le q a ht.2).trans hQ))
  have h₂ (j : J) : (∫ t in (0:ℝ)..q a, source h (Function.update q a t) (next a j) b) ≤
      (∫ t in (0:ℝ)..q a, vacuum h (Function.update q a t)) * response h 1 (next a j) b := by
    rw [← intervalIntegral.integral_mul_const]
    have hs := (continuous_source h (next a j) b).comp hu
    refine intervalIntegral.integral_mono_on (show 0 ≤ q a from hq a)
      (hs.intervalIntegrable _ _) ((hv₁.mul continuous_const).intervalIntegrable _ _) ?_
    intro t ht
    rw [source_eq]
    exact mul_le_mul_of_nonneg_left (response_mono h ((update_le q a ht.2).trans hQ) _ _)
      (vacuum_pos h _).le
  rw [intervalIntegral.integral_mul_const,terminal,mul_right_comm _ _ (vacuum h 1),
    mul_add,add_mul]
  refine add_le_add ?_ ?_
  · split <;> simp [h₁]
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc,mul_left_comm _ (v a j)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (h₂ j) (vacuum_pos g 1).le).trans
      ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right h₁
        (response_nonneg h 1 (next a j) b)))) (hv a j)

private theorem evaluate (a : I) :
    endpoint g 1 (terminal h v next b) a = vacuum g 1 *
      (response g 1 a b + ∑ i, response g 1 a i * ∑ j, v i j * response h 1 (next i j) b) := by
  simp only [endpoint,terminal,add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,source_eq]
  rw [mul_add,Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by ring)

/-- Cut at the first additional jump. Multiple possible directions at
the same site are summed, without choosing a preferred orientation. -/
theorem first_many (hv : ∀ i j, 0 ≤ v i j)
    (hvac : ∀ r, 0 ≤ r → r ≤ 1 → vacuum h r * vacuum g 1 ≤ vacuum g r * vacuum h 1)
    (hjump : ∀ (i : I) (f : I → ℝ),
      (∑ j, h.jump i j * f j) = (∑ j, g.jump i j * f j) + ∑ j, v i j * f (next i j))
    (a : I) :
    response h 1 a b ≤ response g 1 a b +
      ∑ i, response g 1 a i * ∑ j, v i j * response h 1 (next i j) b := by
  have hc : source h 1 a b * vacuum g 1 ≤ endpoint g 1 (terminal h v next b) a * vacuum h 1 := by
    refine Sector.compare g (F := fun i q => source h q i b * vacuum g 1)
      (G := fun i q => endpoint g q (terminal h v next b) i * vacuum h 1)
      (fun i => (continuous_source h i b).mul continuous_const)
      (fun i => (continuous_endpoint g _ i).mul continuous_const) zero_le_one ?_ a
    intro q hq hQ i
    right
    rw [source_step h q hq,hjump,endpoint_step g q hq]
    simp only [intervalIntegral.integral_mul_const,← mul_assoc,← Finset.sum_mul]
    have hs := stop_le g h v next b hv hvac hq hQ i
    rw [intervalIntegral.integral_mul_const] at hs
    linarith only [hs]
  rw [source_eq,evaluate] at hc
  apply le_of_mul_le_mul_left _ (mul_pos (vacuum_pos h 1) (vacuum_pos g 1))
  exact le_trans (le_of_eq (by ring)) (hc.trans_eq (by ring))

end Many

/-- A first-jump inequality for arbitrary nonnegative added rates, with
no bound on their sizes. The next vertex after the extra jump can depend
on its starting site. -/
theorem first (v : I → ℝ) (next : I → I) (b : I) (hv : 0 ≤ v)
    (hvac : ∀ r, 0 ≤ r → r ≤ 1 → vacuum h r * vacuum g 1 ≤ vacuum g r * vacuum h 1)
    (hjump : ∀ (i : I) (f : I → ℝ),
      (∑ j, h.jump i j * f j) = (∑ j, g.jump i j * f j) + v i * f (next i))
    (a : I) :
    response h 1 a b ≤ response g 1 a b +
      ∑ i, response g 1 a i * v i * response h 1 (next i) b := by
  simpa only [Fintype.sum_unique,← mul_assoc] using
    first_many g h (J := Unit) (fun i _ => v i) (fun i _ => next i) b
      (fun i _ => hv i) hvac (fun i f => by simpa using hjump i f) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
end
