module

public import ONModel3D.StatisticalMechanics.LayerBridge.Trial
public import ONModel3D.StatisticalMechanics.LayerChain.Density
public import ONModel3D.StatisticalMechanics.Prism.Ends
import Mathlib.Tactic.Ring

/-! The finite-section log density ratio for the middle trial segment
in ising-ii/lateral.md, lines 68–74. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open MeasureTheory Prism LayerChain

variable {N : ℕ+} (D : Stack N) (hβ : 0 ≤ D.β)

private theorem weight_product (n : ℕ) (σ : SpinConfiguration N) :
    freeWeight D.β (column D.k D.B D.bottom n) σ =
      (spin N D.B hβ).b (D.row 0 σ) * (spin N D.B hβ).b (D.row n σ) *
        ∏ i ∈ Finset.range n, (spin N D.B hβ).T (D.row i σ) (D.row (i+1) σ) := by
  have hr (i : ℕ) : rowAt D.k D.B (D.bottom + i) σ = D.row i σ := rfl
  induction n with
  | zero =>
    have h0 := hr 0
    rw [Nat.cast_zero, add_zero] at h0
    rw [column_zero, freeWeight_level, h0, Finset.prod_range_zero, mul_one, spin_b,
      ← sq, endWeight_sq]
  | succ n ih =>
    have hw := freeWeight_split D.β D.flat D.bottom n 0 σ
    rw [Nat.add_zero, column_zero, freeWeight_level, ← endWeight_sq,
      show D.bottom + n + 1 = D.bottom + (↑(n+1 : ℕ) : ℤ) by omega, hr, hr] at hw
    rw [hw, ih, Finset.prod_range_succ, spin_T, spin_b]
    ring

theorem log_ratio (n : ℕ) (σ : SpinConfiguration N) :
    Real.log (freeWeight D.β (column D.k D.B D.bottom n) σ) - Real.log (D.density n σ) =
      Real.log ((spin N D.B hβ).b (D.row 0 σ)) + Real.log ((spin N D.B hβ).b (D.row n σ)) -
        Real.log (D.marginal (D.row 0 σ)) +
        ∑ i ∈ Finset.range n, stepLog D hβ (D.row i σ, D.row (i+1) σ) := by
  let A := spin N D.B hβ
  let T (i : ℕ) := A.T (D.row i σ) (D.row (i+1) σ)
  let P (i : ℕ) := D.transition (D.row i σ, D.row (i+1) σ)
  have ht (i : ℕ) : 0 < T i := A.T_pos _ _
  have hp (i : ℕ) : 0 < P i := D.transition_pos _
  rw [weight_product D hβ]
  change Real.log (A.b (D.row 0 σ) * A.b (D.row n σ) * ∏ i ∈ Finset.range n, T i) -
    Real.log (D.marginal (D.row 0 σ) * ∏ i ∈ Finset.range n, P i) =
    Real.log (A.b (D.row 0 σ)) + Real.log (A.b (D.row n σ)) - Real.log (D.marginal (D.row 0 σ)) +
      ∑ i ∈ Finset.range n, (Real.log (T i) - Real.log (P i))
  rw [Real.log_mul (mul_pos (A.b_pos _) (A.b_pos _)).ne'
      (Finset.prod_pos (fun i _ => ht i)).ne',
    Real.log_mul (A.b_pos _).ne' (A.b_pos _).ne',
    Real.log_mul (D.marginal_pos _).ne' (Finset.prod_pos (fun i _ => hp i)).ne',
    Real.log_prod (fun i _ => (ht i).ne'), Real.log_prod (fun i _ => (hp i).ne'),
    Finset.sum_sub_distrib]
  ring

theorem integral_log_ratio (n : ℕ) :
    (∫ σ, Real.log (freeWeight D.β (column D.k D.B D.bottom n) σ) -
      Real.log (D.density n σ) ∂D.μ.toMeasure) =
    2 * meanLog D (spin N D.B hβ).b - meanLog D D.marginal + n * increment D hβ := by
  have hi (f : C(D.Row, ℝ)) (hf : ∀ x, 0 < f x) (j : ℕ) :
      Integrable (fun σ => Real.log (f (D.row j σ))) D.μ.toMeasure :=
    ((f.continuous.comp (D.continuous_row j)).log
      (fun _ => (hf _).ne')).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (i : ℕ) : Integrable
      (fun σ => stepLog D hβ (D.row i σ, D.row (i+1) σ)) D.μ.toMeasure :=
    ((stepLog D hβ).continuous.comp ((D.continuous_row i).prodMk
      (D.continuous_row (i+1)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb := hi _ (spin N D.B hβ).b_pos
  have hm := hi _ D.marginal_pos 0
  have ha := (hb 0).fun_add (hb n)
  simp_rw [log_ratio D hβ n]
  rw [integral_add (ha.sub' hm) (integrable_finsetSum _ fun i _ => hj i),
    integral_sub ha hm, integral_add (hb 0) (hb n),
    integral_finsetSum _ (fun i _ => hj i), integral_row_log D 0 (spin N D.B hβ).b_pos,
    integral_row_log D n (spin N D.B hβ).b_pos, integral_row_log D 0 D.marginal_pos]
  simp only [integral_stepLog, Finset.sum_const, Finset.card_range, nsmul_eq_mul, two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
