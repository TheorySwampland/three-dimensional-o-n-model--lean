module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Continuous

/-! Positivity after inserting the wall interactions of sector/fold.md.
Products of real characters average the two choices of orientation.
The exponential series converges in the algebra of continuous functions,
as in the angular comparison in Bridge.Position.Expansion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory StatisticalMechanics.PhaseDiagram XY NonGaussian.Bridge

variable {I E D : Type}

private def wallFactor (p : XY.Charge I) (l : List I) : C(Sample I, ℝ) :=
  ⟨fun z => re (p z.1) * word (first 1 z) l,
    ((continuous_re.comp (map_continuous p)).comp continuous_fst).mul
      ((continuous_word l).comp (continuous_first 1))⟩

private theorem wallFactor_mul (p q : XY.Charge I) (l m : List I) :
    wallFactor p l * wallFactor q m =
      (2 : ℝ)⁻¹ • (wallFactor (p * q) (l ++ m) + wallFactor (p / q) (l ++ m)) := by
  ext z
  change re (p z.1) * word (first 1 z) l * (re (q z.1) * word (first 1 z) m) =
    (2 : ℝ)⁻¹ * (re (p z.1 * q z.1) * word (first 1 z) (l ++ m) +
      re (p z.1 / q z.1) * word (first 1 z) (l ++ m))
  rw [real_mul, real_div]
  simp only [word, List.map_append, List.prod_append]
  ring

private theorem wall_pow_nonneg [Fintype I] [Fintype D]
    (L : C(Sample I, ℝ) →L[ℝ] ℝ) (hL : ∀ p l, 0 ≤ L (wallFactor p l))
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (p : D → XY.Charge I) (l : D → List I)
    (n : ℕ) (q : XY.Charge I) (m : List I) :
    0 ≤ L (wallFactor q m * (∑ d, w d • wallFactor (p d) (l d)) ^ n) := by
  induction n generalizing q m with
  | zero =>
    rw [pow_zero, mul_one]
    exact hL q m
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_nonneg fun d _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, wallFactor_mul,
      smul_mul_assoc, map_smul, smul_eq_mul, add_mul, map_add]
    exact mul_nonneg (hw d) (mul_nonneg (by positivity) (add_nonneg (ih _ _) (ih _ _)))

/-- Nonnegativity of every individual reading gives nonnegativity with
any finite collection of nonnegative wall couplings. -/
theorem wall_nonneg [Fintype I] [Fintype E] [Fintype D]
    (g : Graph I E) {c : ℝ} {P : Pay I} (hr : ∀ p l, 0 ≤ read g c P 1 p l)
    (w : D → ℝ) (hw : ∀ d, 0 ≤ w d) (p : D → XY.Charge I) (l : D → List I) :
    0 ≤ ∫ z : Sample I, cost g c P z.1 (first 1 z) (second 1 z) *
      Real.exp (∑ d, w d * (re (p d z.1) * word (first 1 z) (l d))) ∂law I := by
  let L := ReflectionKernel.functional (law I) ⟨_, continuous_cost g c P 1⟩ (ContinuousMap.id _)
  let H := ∑ d, w d • wallFactor (p d) (l d)
  have hL (q : XY.Charge I) (m : List I) : 0 ≤ L (wallFactor q m) := by
    refine (hr q m).trans_eq (integral_congr_ae ?_)
    filter_upwards with z using mul_comm _ _
  have he : wallFactor (1 : XY.Charge I) [] = 1 := by
    ext z
    change re 1 * 1 = 1
    simp [re]
  have hs := L.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) H)
  have hn (n : ℕ) : 0 ≤ L (((n.factorial : ℝ)⁻¹) • H ^ n) := by
    rw [map_smul, smul_eq_mul]
    have h := wall_pow_nonneg L hL w hw p l n 1 []
    rw [he, one_mul] at h
    exact mul_nonneg (by positivity) h
  refine ((hn 0).trans (le_hasSum hs 0 fun n _ => hn n)).trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  change cost g c P z.1 (first 1 z) (second 1 z) * NormedSpace.exp H z = _
  unfold H
  rw [Laplace.exp_apply, ContinuousMap.sum_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
end
