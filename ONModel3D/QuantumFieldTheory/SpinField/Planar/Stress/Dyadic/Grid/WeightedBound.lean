module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Center

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Bounds for arbitrary affine chain coefficients -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ}
    {M a B L : ℝ} {w : Weight I}

private theorem weight_chain_bound (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w) (y : I × Fin 2 → ℝ) (n : ℕ) (hn : n ≤ 3) :
    |chain ν M w T y n| ≤
      dimension I ^ 3 * (6 ^ 3 * ((L * M ^ 3) *
        (Posterior.mixedCost a B * Posterior.size y ^ 3))) := by
  classical
  have hC := Posterior.mixedCost_pos ha hB
  have hy := Posterior.size_pos y
  have hD := dimension_pos I
  let U := (L * M ^ 3) * (Posterior.mixedCost a B * Posterior.size y ^ 3)
  have hU : 0 ≤ U := by unfold U; positivity
  have hsum (i : Fin n → I) :
      |if Included T M n i then
        ∑ b : Fin n → Posterior.Axis, w n i b *
          Posterior.mixed ν T.signal T.velocity y n i b
      else 0| ≤ 6 ^ 3 * U := by
    split
    next h =>
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (b : Fin n → Posterior.Axis) :
          |w n i b *
            Posterior.mixed ν T.signal T.velocity y n i b| ≤ U := by
        rw [abs_mul]
        exact mul_le_mul (hw n hn i h b)
          (Posterior.mixed_bound ha hB (hT.signal ν (Or.inl rfl)) hT.velocity y n i b)
          (abs_nonneg _) (by positivity)
      refine (Finset.sum_le_sum (fun b _ => hterm b)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Posterior.Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat]
      rw [show (2 : ℝ) * 3 = 6 by norm_num]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hU
    next => rw [abs_zero]; positivity
  rw [chain, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
  have hfac : (n.factorial : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  refine (mul_le_of_le_one_left (abs_nonneg _) hfac).trans
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hsum i).trans ?_))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (card_le_dimension I) n).trans (pow_le_pow_right₀ (one_le_dimension I) hn)) (by positivity)

theorem strain_bound (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w) (y : I × Fin 2 → ℝ) :
    |strain ν M w T y| ≤
      (L / 4096) * scorePrice a B * M ^ 3 * dimension I ^ 3 * Posterior.size y ^ 3 := by
  refine (abs_add_le _ _).trans ((add_le_add (weight_chain_bound hT ha hB hM hL hw y 2 (by decide))
    (weight_chain_bound hT ha hB hM hL hw y 3 le_rfl)).trans_eq ?_)
  unfold scorePrice
  ring

theorem strain_report (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : 0 ≤ L) (hw : Bounded T M L w) (σ : SpinConfiguration 2)
    (ξ : I × Fin 2 → ℝ) :
    ‖strain ν M w T (Mesh.Grid.report T σ ξ)‖ ≤ (L / 4096 * factor a B M I) *
      (1 + twelfth (fun u => T.signal u σ) + twelfth ξ) := by
  let _ : Nonempty I := ⟨T.root⟩
  let x := fun u => T.signal u σ
  let C := 1 + twelfth x + twelfth ξ
  have hc : 1 ≤ C := by
    unfold C
    linarith [twelfth_nonneg x, twelfth_nonneg ξ]
  have hy : Posterior.size (Mesh.Grid.report T σ ξ) ^ 3 ≤ (5 * dimension I) ^ 3 * C := by
    have hq := dimension_pos I
    have hv := Posterior.size_pos (Mesh.Grid.report T σ ξ)
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact (size_six x ξ).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide)) (by positivity))
  rw [Real.norm_eq_abs]
  have hC := scorePrice_pos ha hB
  have hd := dimension_pos I
  refine (strain_bound hT ha hB hM hL hw _).trans
    ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  unfold factor C x
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
