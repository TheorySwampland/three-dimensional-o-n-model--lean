module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Determinant.Evolution

/-!
# Determinants across a chain of visible annular records

For each adjacent pair the transfer is an integral with a bounded
kernel and a bounded-mass density on a common compact state space.
No relation between different transfer kernels is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant

open MeasureTheory
open scoped BigOperators

open Matrix Real

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {k n : ℕ}
    {p : ℕ → X → ℝ} {K : ℕ → X → X → ℝ} {B D : Fin k → ℝ} {C : ℝ}
    {F G : Fin k → X → ℝ}

/-- Uniform signed-minor estimate with the factorial gain at every
intermediate annulus. The endpoint costs appear only once. -/
theorem det_pair_le (hC : 0 ≤ C)
    (hp : ∀ i ≤ n, Continuous (p i)) (hp0 : ∀ i ≤ n, ∀ x, 0 ≤ p i x)
    (hm : ∀ i ≤ n, (∫ x, p i x ∂ν) ≤ C)
    (hK : ∀ i < n, Continuous (Function.uncurry (K i)))
    (hu : ∀ i < n, ∀ x y, |K i x y| ≤ C)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i)
    (hf : ∀ i x, |F i x| ≤ B i) (hg : ∀ i x, |G i x| ≤ D i) :
    |(Matrix.of fun i j => pair ν p K (F i) (G j) n).det| ≤
      (exp 1 * C)^k * (∏ i, B i) * (∏ i, D i) *
        ((√(exp 1) * C^2)^k / √(k.factorial : ℝ))^n := by
  have hp' : ∀ i < n, Continuous (p i) := fun i hi => hp i hi.le
  let E (i : Fin k) := evolve ν p K (F i) n
  have he (i : Fin k) : Continuous (E i) := continuous_evolve _ (hF i) hp' hK
  have hE := det_evolve_le hC hp' (fun i hi => hp0 i hi.le)
    (fun i hi => hm i hi.le) hK hu hF hB hf
  have hg' (y : Fin k → X) : |(sample G y).det| ≤ (∏ i, D i) * size k :=
    det_le (M := sample G y) hD fun i j => hg i (y j)
  have hv : 0 ≤ (∏ i, B i) * size k := mul_nonneg (Finset.prod_nonneg (fun i _ => hB i))
    (size_nonneg k)
  change |(kernel ν (p n) E G).det| ≤ _
  refine (kernel_le (mul_nonneg hv (pow_nonneg (gain_nonneg _ _) _))
    (mul_nonneg (Finset.prod_nonneg (fun i _ => hD i)) (size_nonneg k))
    (hp n le_rfl) (hp0 n le_rfl) (hm n le_rfl) he hG hE hg').trans_eq ?_
  exact pair_cost _ _ _ (gain k C ^ n) _

/-- If both endpoint bounds include the common cut cost, the same
enlarged constant works in front and at every step. -/
theorem det_pair_le_scaled (hC : 1 ≤ C)
    (hp : ∀ i ≤ n, Continuous (p i)) (hp0 : ∀ i ≤ n, ∀ x, 0 ≤ p i x)
    (hm : ∀ i ≤ n, (∫ x, p i x ∂ν) ≤ C)
    (hK : ∀ i < n, Continuous (Function.uncurry (K i)))
    (hu : ∀ i < n, ∀ x y, |K i x y| ≤ C)
    (hF : ∀ i, Continuous (F i)) (hG : ∀ i, Continuous (G i))
    (hB : ∀ i, 0 ≤ B i) (hD : ∀ i, 0 ≤ D i)
    (hf : ∀ i x, |F i x| ≤ C * B i) (hg : ∀ i x, |G i x| ≤ C * D i) :
    |(Matrix.of fun i j => pair ν p K (F i) (G j) n).det| ≤
      (exp 1 * C^3)^k * (∏ i, B i) * (∏ i, D i) *
        ((exp 1 * C^3)^k / √(k.factorial : ℝ))^n := by
  have hC' := zero_le_one.trans hC
  have h := det_pair_le hC' hp hp0 hm hK hu hF hG
    (fun i => mul_nonneg hC' (hB i)) (fun i => mul_nonneg hC' (hD i)) hf hg
  have he : √(exp 1) ≤ exp 1 :=
    Real.sqrt_le_self_iff.mpr (.inr (Real.one_le_exp_iff.mpr zero_le_one))
  have hstep : √(exp 1) * C^2 ≤ exp 1 * C^3 :=
    mul_le_mul he (pow_le_pow_right₀ hC (by decide : 2 ≤ 3)) (sq_nonneg _) (Real.exp_pos _).le
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const] at h
  have hx : (exp 1 * C)^k * (C^k * ∏ i, B i) * (C^k * ∏ i, D i) =
      (exp 1 * C^3)^k * (∏ i, B i) * (∏ i, D i) := by
    rw [mul_pow, mul_pow, pow_right_comm C 3]
    ring
  rw [hx] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hstep k)
      (Real.sqrt_nonneg _)) n)
    (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hB i))
      (Finset.prod_nonneg fun i _ => hD i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant
end
