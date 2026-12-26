module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Window.Tip

/-! For each fixed center and branch path, first undo both bonds, then
insert the two new endpoint functions. The multiplier bound is independent
of both the original graph and the number of readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window

open MeasureTheory Finset Four.Stream LeeYang Moderate
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {β s Δ a B : ℝ}

variable (G : Graph N V E) (e : E)
variable {L : Arm → ℝ}

theorem norm_undo {i j : Fin N} (hij : i ≠ j) (hβ : 0 < β) (y z : Spin N) :
    ‖Complex.exp (-(β:ℂ) * Trace.bond i j 0 y z)‖ ≤ Real.exp β := by
  have hs : ‖Trace.bond i j 0 y z‖ ≤ 1 := by
    rw [← Normal.dot_bond, Normal.dot_zero, Complex.norm_real, Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Trace.norm_coord_le hij _)).trans
      (Trace.norm_coord_le hij _)
  rw [Complex.norm_exp, Real.exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hβ.le]
  exact mul_le_of_le_one_right hβ.le hs

theorem norm_strip (σ : V → Spin N) :
    ‖strip G e 0 σ‖ ≤ Real.exp (2 * G.β * Real.cosh 1) := by
  rw [strip, norm_mul]
  refine (mul_le_mul (norm_undo G.axes.cd G.pos _ _)
    (norm_undo G.axes.ab G.pos _ _) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul, Real.exp_le_exp]
  exact le_mul_of_one_le_right (mul_nonneg (by norm_num) G.pos.le) (Real.one_le_cosh _)

theorem norm_packet (hs : 0 ≤ s) (ha : |a| ≤ 1) (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1))
    (x : Sample m) (σ : V → Spin N) : ‖packet G e s a L x σ‖ ≤ bound G.β x := by
  rw [packet, insertions, norm_mul, norm_mul, bound_eq]
  exact mul_le_mul
    (mul_le_mul (norm_side G hs ha hL x true _) (norm_side G hs ha hL x false _)
      (norm_nonneg _) (allowance_pos _ _).le)
    (norm_strip G e _) (norm_nonneg _)
    (mul_nonneg (allowance_pos _ _).le (allowance_pos _ _).le)

variable [Fintype V] {W : (V → Spin N) → ℂ}

theorem pointwise (hs : 0 ≤ s) (ha : |a| ≤ 1)
    (hL : ∀ i, L i ∈ Set.Icc 1 (Real.exp 1)) (hW : Continuous W)
    (hins : Trace.Inserts (G.u e) (G.v e) W B) (x : Sample m) :
    ‖∫ σ, insertions G e s a L x σ * (strip G e a σ * W σ) ∂prior V N‖ ≤
      bound G.β x * B := by
  have h₁ := remove_bond hins hW G.axes.ab a G.pos.le
  have h₂ := remove_bond h₁
    ((continuous_const.mul (Trace.continuous_bond _ _ _ _ _)).cexp.mul hW) G.axes.cd 0 G.pos.le
  have h := h₂.bound (allowance_pos x true).le (allowance_pos x false).le
    (continuous_side G s a L x true) (continuous_side G s a L x false)
    (norm_side G hs ha hL x true) (norm_side G hs ha hL x false)
  simp only [strip, insertions, mul_assoc] at h ⊢
  refine h.trans ?_
  have hB := (norm_nonneg _).trans hins.norm_le
  rw [bound_eq, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hB) (allowance_pos _ _).le)
    (allowance_pos _ _).le
  rw [Real.cosh_zero, mul_one, two_mul]
  exact add_le_add (le_mul_of_one_le_right G.pos.le (Real.one_le_cosh _))
    (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (ha.trans_eq abs_one.symm)) G.pos.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Window
end
