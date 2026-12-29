module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedMeasure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Envelope

/-! Polynomial growth of bounded affine and correction scores
under one prior. The local thermal channels all use the same row,
so no estimate under a critical free cube enters here. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Grid (Law Included dimension factor noiseMoment twelfth noise)
open Response.Root (chain strain root Bounded Weight)

variable {I : Type} [Fintype I] {T : Grid.Table I} {ν : Law}
    {a B L M : ℝ} {w : Weight I}

private theorem estimate {J : Type} [Fintype J] {f : J → ℝ} {U V : ℝ}
    (hv : (Fintype.card J : ℝ) ≤ V) (hu : 0 ≤ U) (hf : ∀ j, |f j| ≤ U) :
    |∑ j, f j| ≤ V * U := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun j _ => hf j).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv hu

private theorem tuple_bound (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w)
    (hS : ∀ u, Posterior.Controlled ν a B (T.signal u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (T.velocity i b j))
    (y : I × Fin 2 → ℝ) (n : ℕ) (hn : n ≤ 3) :
    |chain ν M w T y n| ≤ dimension I ^ 3 *
      (6 ^ 3 * (L * M ^ 3 * (Posterior.mixedCost a B * Posterior.size y ^ 3))) := by
  classical
  have hc := Posterior.mixedCost_pos ha hB
  have hy := Posterior.size_pos y
  have ht : (Fintype.card (Fin n → I) : ℝ) ≤ dimension I ^ 3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Grid.card_le_dimension I) n).trans
      (pow_le_pow_right₀ (Grid.one_le_dimension I) hn)
  have hu : (Fintype.card (Fin n → Posterior.Axis) : ℝ) ≤ 6 ^ 3 := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      show (Fintype.card Posterior.Axis : ℝ) = 6 by
        norm_num [Posterior.Axis,Fintype.card_prod]]
    exact pow_le_pow_right₀ (by norm_num) hn
  have hf : (n.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  rw [chain,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hf).trans
    (estimate ht (by positivity) fun i => ?_)
  split
  next hi =>
    refine estimate hu (by positivity) fun b => ?_
    rw [abs_mul]
    exact mul_le_mul (hw _ hn _ hi b) (Posterior.mixed_bound ha hB hS hV y n i b)
      (abs_nonneg _) (by positivity)
  rw [abs_zero]
  positivity

theorem report_bound (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w)
    (hS : ∀ u, Posterior.Controlled ν a B (T.signal u))
    (hV : ∀ i b j, Posterior.Controlled ν a B (T.velocity i b j))
    (σ : SpinConfiguration 2) :
    ‖root ν M w T σ‖ ≤ L / 4096 * factor a B M I *
      (1 + Fintype.card (I × Fin 2) * noiseMoment + twelfth (fun u => T.signal u σ)) := by
  let x := fun u => T.signal u σ
  have hi := ((integrable_const (μ := noise I) (1 + twelfth x)).add
    (Grid.noise_integral I).1).const_mul (L / 4096 * factor a B M I)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun ξ => ?_)).trans_eq ?_
  · let y := Grid.report T σ ξ
    have he : |strain ν M w T y| ≤ L / 4096 * Grid.scorePrice a B * M ^ 3 *
        dimension I ^ 3 * Posterior.size y ^ 3 := by
      have h := tuple_bound ha hB hM hL hw hS hV y
      refine (abs_add_le _ _).trans ((add_le_add (h 2 (by decide)) (h 3 le_rfl)).trans_eq ?_)
      unfold Grid.scorePrice
      ring
    have hy : Posterior.size y ^ 3 ≤ (5 * dimension I)^3 * (1 + twelfth x + twelfth ξ) := by
      let _ : Nonempty I := ⟨T.root⟩
      have h₁ := Grid.dimension_pos I
      have h₂ := Posterior.size_pos y
      have hn : 1 ≤ 1 + twelfth x + twelfth ξ :=
        le_add_of_le_of_nonneg (le_add_of_nonneg_right (Grid.twelfth_nonneg _))
          (Grid.twelfth_nonneg _)
      refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow,← pow_mul,← pow_mul]
      exact (Grid.size_six x ξ).trans
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) (by positivity))
    rw [Real.norm_eq_abs]
    have hq := Grid.dimension_pos I
    have hs := Grid.scorePrice_pos ha hB
    refine he.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
    simp only [Pi.add_apply,factor]
    ring
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) (Grid.noise_integral I).1,
    integral_const, probReal_univ, one_smul, (Grid.noise_integral I).2, add_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
