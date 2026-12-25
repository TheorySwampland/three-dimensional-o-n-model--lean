module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Marginal

/-! Exponential moments of the differences between sites, blocks and the whole torus under
the action with pendants, section 3, item 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory LeeYang PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {a b : Fin N} {F : Spin N → ℝ} {C : ℝ}

theorem continuous_coordinate (c : Fin N) : Continuous fun s : Spin N => s.val c :=
  (EuclideanSpace.proj c).continuous.comp continuous_subtypeVal

theorem continuous_density (hab : a ≠ b) (z : Disc a b) : Continuous (density hab z) := by
  have hc : Continuous (Function.uncurry fun (s : Spin N) (x : Circle) =>
      Real.exp ⟪s.val, (joinSpin hab (z, x)).val⟫_ℝ) :=
    ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp
      ((continuous_joinSpin hab).comp (continuous_const.prodMk continuous_snd)))).rexp
  have h := continuous_parametric_integral_of_continuous (μ := XY.uniform) hc
    (s := Set.univ) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- A multiple of a dominated reading. -/
theorem dominated_const_mul (hd : Dominated β F C) (c : ℝ) :
    Dominated β (fun s => c * F s) (c ^ 2 * C) := by
  intro k w hw g
  have h := hd k w hw fun e => c * g e
  have h1 : C * ∑ e, (c * g e) ^ 2 = c ^ 2 * C * ∑ e, g e ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    ring
  have h2 (σ : DyadicTorus k → Spin N) :
      ∑ e, c * g e * (F (σ e.1) - F (σ (Large.target (dyadicProjection k) e))) =
        ∑ e, g e * (c * F (σ e.1) - c * F (σ (Large.target (dyadicProjection k) e))) :=
    Finset.sum_congr rfl fun e _ => by ring
  simpa only [h1, h2] using h

variable (a b) (k : ℕ) (s h : ℝ)

/-- The values of a reading at the lattice spins. -/
def field (F : Spin N → ℝ) (σ : Vertex (DyadicTorus k) → Spin N) (x : DyadicTorus k) : ℝ :=
  F (σ (.inl x))

/-- The differences between the sites and their blocks of side `R`. -/
theorem mean_exp_block_le (hF : Continuous F) (hC : 0 ≤ C) (hd : Dominated β F C)
    (w : DyadicTorus k → ℝ) {R : ℕ} (hR : 0 < R) :
    mean (dyadicAction β a b k s h) (fun σ => Real.exp (∑ x, w x *
      (field k F σ x - block R (field k F σ) x))) ≤
        Real.exp (C * (9 * (R : ℝ) ^ 2 * ∑ x, w x ^ 2)) := by
  obtain ⟨g, h1, h2⟩ := exists_block_table w hR
  simp only [h1]
  exact (mean_exp_edge_le a b k s h hF hd g).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hC))

/-- The difference between a block of dyadic side and the mean over the torus. -/
theorem mean_exp_full_le (hF : Continuous F) (hC : 0 ≤ C) (hd : Dominated β F C)
    (x : DyadicTorus k) {i : ℕ} (hi : i ≤ k + 2) (z : ℝ) :
    mean (dyadicAction β a b k s h) (fun σ => Real.exp (z * (block (2 ^ i) (field k F σ) x -
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, field k F σ y))) ≤
        Real.exp (C * (121 * z ^ 2 / (2:ℝ) ^ i)) := by
  obtain ⟨g, h1, h2⟩ := exists_full_table x hi
  have h3 (σ : Vertex (DyadicTorus k) → Spin N) : z * (block (2 ^ i) (field k F σ) x -
      (Fintype.card (DyadicTorus k) : ℝ)⁻¹ * ∑ y, field k F σ y) =
        ∑ e, z * g e * (F (σ (.inl e.1)) -
          F (σ (.inl (Large.target (dyadicProjection k) e)))) := by
    rw [← block_full _ x, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => (mul_assoc _ _ _).symm
  simp only [h3]
  refine (mean_exp_edge_le a b k s h hF hd fun e => z * g e).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hC))
  simp only [mul_pow, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg z)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
