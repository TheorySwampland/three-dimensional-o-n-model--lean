module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Node
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

/-!
# Geometric accuracy of interpolation along a coordinate line

Bound the Taylor remainder by summing Cauchy estimates. Polynomial
reproduction converts it into a bound for the interpolation error at
any point near the grid.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Finset Metric Polynomial

variable {R M q : ℝ} {f : ℂ → ℂ}

private def term (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0

private theorem term_bound (hR : 0 < R) (hM : 0 ≤ M)
    (hd : DifferentiableOn ℂ f (ball 0 (2 * R))) (hb : ∀ z ∈ ball 0 (2 * R), ‖f z‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ q * R) (j : ℕ) :
    ‖term f j * z ^ j‖ ≤ M * q ^ j := by
  have hi : closedBall (0 : ℂ) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith only [hR])
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR
    (hd.diffContOnCl_ball hi) (fun w hw => hb w (hi (sphere_subset_closedBall hw)))
  rw [term, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (by positivity))
    (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow]
  field_simp

/-- A uniform degree-`m` approximation using the first `m` Taylor terms. -/
theorem taylor_approximation (hR : 0 < R) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hd : DifferentiableOn ℂ f (ball 0 (2 * R))) (hb : ∀ z ∈ ball 0 (2 * R), ‖f z‖ ≤ M)
    (m : ℕ) : ∃ P : ℂ[X], P.natDegree ≤ m ∧
      ∀ z : ℂ, ‖z‖ ≤ q * R → ‖f z - P.eval z‖ ≤ 2 * M * q ^ m := by
  let P := ∑ j ∈ range m, C (term f j) * X ^ j
  refine ⟨P, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro j hj
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow j).le.trans (mem_range.mp hj).le)
  intro z hz
  have hz' : z ∈ ball (0 : ℂ) (2 * R) := by
    rw [mem_ball_zero_iff]
    exact hz.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hq']) hR)
  have hs : HasSum (fun j => term f j * z ^ j) (f z) := by
    refine (Complex.hasSum_taylorSeries_on_ball hd hz').congr_fun ?_
    intro j
    rw [term, smul_eq_mul, smul_eq_mul, sub_zero, mul_comm (z ^ j), mul_assoc]
  have ht : HasSum (fun j => term f (j + m) * z ^ (j + m)) (f z - P.eval z) := by
    refine (hasSum_nat_add_iff (f := fun j => term f j * z ^ j) m).mpr ?_
    simpa only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, sub_add_cancel] using hs
  have hg := (hasSum_geometric_of_lt_one hq (by linarith only [hq'])).mul_left (M * q ^ m)
  refine (ht.norm_le_of_bounded hg (fun j =>
    (term_bound hR hM hd hb hz (j + m)).trans_eq ?_)).trans ?_
  · rw [add_comm j, pow_add, mul_assoc]
  have hq2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hq'] : 0 < 1 - q)]
    linarith only [hq']
  exact (mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ M * q ^ m)).trans_eq (by ring)

/-- One-coordinate interpolation in the smaller disk. -/
theorem interpolation_error (hR : 0 < R) (hM : 0 ≤ M) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hd : DifferentiableOn ℂ f (ball 0 (2 * R))) (hb : ∀ z ∈ ball 0 (2 * R), ‖f z‖ ≤ M)
    {m : ℕ} {u d B : ℝ} {z : ℂ} (hB : 1 ≤ B) (hd' : 0 < d)
    (hn : ∀ j ≤ m, ‖node u d j‖ ≤ q * R) (hz : ‖z‖ ≤ q * R)
    (hw : (∑ i ∈ range (m + 1), ‖weight m u d z i‖) ≤ B) :
    ‖interpolate m u d f z - f z‖ ≤ B * (4 * M * q ^ m) := by
  obtain ⟨P, hP, he⟩ := taylor_approximation hR hM hq hq' hd hb m
  have hs := interpolate_bound (f := fun w => f w - P.eval w) hw (E := 2 * M * q ^ m)
    (by positivity) (fun j hj => he _ (hn j hj))
  rw [← interpolate_sub, interpolate_poly u hd' hP] at hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.eval z) _).trans ?_
  rw [norm_sub_rev (P.eval z)]
  have hle := le_mul_of_one_le_left (by positivity : 0 ≤ 2 * M * q ^ m) hB
  exact (add_le_add hs ((he z hz).trans hle)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
