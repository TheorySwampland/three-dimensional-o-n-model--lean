module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Wave

/-!
# A common integrable envelope for a finite magnetic table

The largest coordinate suffices. No independence of the signals is
required, and the empty table has envelope one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
  {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

def mass (c : ℝ) (S : I → Ω → ℝ) (ω : Ω) :=
  1 + ∑ i, Real.exp (c * (S i ω) ^ 2)

omit [MeasurableSpace Ω] in
theorem mass_one (c : ℝ) (S : I → Ω → ℝ) (ω : Ω) : 1 ≤ mass c S ω :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [MeasurableSpace Ω] in
theorem mass_max (c : ℝ) (S : I → Ω → ℝ) (ω : Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ (∀ i, |S i ω| ≤ A) ∧ Real.exp (c * A ^ 2) ≤ mass c S ω := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    refine ⟨0, le_rfl, fun i => isEmptyElim i, ?_⟩
    simpa using mass_one c S ω
  | inr hi =>
    obtain ⟨i, _, he⟩ := Finset.exists_max_image Finset.univ
      (fun i => |S i ω|) Finset.univ_nonempty
    refine ⟨|S i ω|, abs_nonneg _, fun j => he j (Finset.mem_univ j), ?_⟩
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => Real.exp (c * (S j ω) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem integrable_mass (h : ∀ i, Posterior.Controlled ν c B (S i)) :
    Integrable (mass c S) ν.toMeasure :=
  (integrable_const (1 : ℝ)).add (integrable_finsetSum _ fun i _ => (h i).integrable_exp)

theorem integral_mass (h : ∀ i, Posterior.Controlled ν c B (S i)) :
    (∫ ω, mass c S ω ∂ν.toMeasure) ≤ 1 + Fintype.card I * B := by
  unfold mass
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => (h i).integrable_exp),
    integral_finsetSum _ (fun i _ => (h i).integrable_exp), integral_const,
    probReal_univ, one_smul]
  gcongr
  exact (Finset.sum_le_sum fun i _ => (h i).exp).trans_eq (by simp)

theorem young (hc : 0 < c) (A L : ℝ) :
    Real.exp (2 * (L * A)) ≤ Real.exp (L ^ 2 / c) * Real.exp (c * A ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ hc]
  nlinarith only [sq_nonneg (L - c * A)]

theorem word_integrable (hc : 0 < c) (h : ∀ i, Posterior.Controlled ν c B (S i))
    {m : ℕ} (i : Fin m → I) :
    Integrable (fun ω => ∏ j, S (i j) ω) ν.toMeasure := by
  refine ((integrable_mass h).const_mul (Real.exp ((1 / 2 : ℝ)^2 / c) * m.factorial)).mono'
    (Finset.measurable_fun_prod _ fun j _ => (h (i j)).measurable).aestronglyMeasurable ?_
  filter_upwards with ω
  obtain ⟨A, hA, ha, he⟩ := mass_max c S ω
  have hy := young hc A (1 / 2)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] at hy
  have hfac := (div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)).mp
    (Real.pow_div_factorial_le_exp A hA m)
  calc
    _ ≤ ∏ _ : Fin m, A := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
        (Real.norm_eq_abs _).le.trans (ha (i j))
    _ = A ^ m := by simp
    _ ≤ Real.exp A * m.factorial := hfac
    _ ≤ (Real.exp ((1 / 2 : ℝ) ^ 2 / c) * mass c S ω) * m.factorial := by
      gcongr
      exact hy.trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    _ = _ := by ring

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
