module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Cube
import Mathlib.MeasureTheory.Integral.Marginal

/-! A common choice of shell heights for a finite set of costs.
Only one coordinate is integrated at a time in the hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height

open MeasureTheory
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube volume_cube)
open scoped ENNReal

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ}

def law (n : ℕ) := volume.restrict (cube (Fin n))

instance probability_law (n : ℕ) : IsProbabilityMeasure (law n) :=
  ⟨by rw [law, Measure.restrict_apply_univ, volume_cube]⟩

/-- A uniform single-coordinate bound gives the same bound for the
independent table of all coordinates. -/
theorem marginal {F : (I → Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (i : I) {d : ℝ≥0∞}
    (h : ∀ p, (∫⁻ u in cube (Fin n), F (Function.update p i u)) ≤ d) :
    (∫⁻ p, F p ∂Measure.pi fun _ : I => law n) ≤ d := by
  let μ : I → Measure (Fin n → ℝ) := fun _ => law n
  have he : (∫⁻ _ : I → Fin n → ℝ, d ∂Measure.pi μ) = d := by
    dsimp only [μ]
    rw [lintegral_const, measure_univ, mul_one]
  refine le_trans ?_ he.le
  refine lintegral_le_of_lmarginal_le (μ := μ) {i} hF measurable_const ?_
  rw [lmarginal_singleton, lmarginal_singleton]
  intro p
  simp only [lintegral_const, μ, measure_univ, mul_one]
  exact h p

/-- The selected table works simultaneously for every center and
every possible previously revealed subset of centers. -/
theorem select (F : I × J → (I → Fin n → ℝ) → ℝ≥0∞)
    (hF : ∀ k, Measurable (F k)) {d ε : ℝ} (hd : 0 ≤ d)
    (he : (Fintype.card (I × J) : ℝ) * d < ε)
    (h : ∀ k p, (∫⁻ u in cube (Fin n), F k (Function.update p k.1 u)) ≤ ENNReal.ofReal d) :
    ∃ p, ∀ k, F k p ≤ ENNReal.ofReal ε := by
  let π := Measure.pi (fun _ : I => law n)
  have hi : (∫⁻ p, ∑ k, F k p ∂π) ≤ ENNReal.ofReal ((Fintype.card (I × J) : ℝ) * d) := by
    rw [lintegral_finsetSum _ (fun k _ => hF k)]
    refine (Finset.sum_le_sum fun k _ => marginal (hF k) k.1 (h k)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hl : ENNReal.ofReal ((Fintype.card (I × J) : ℝ) * d) < ENNReal.ofReal ε :=
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hd) |>.mpr he
  by_contra! hf
  apply (hi.trans_lt hl).not_ge
  have hc : (∫⁻ _ : I → Fin n → ℝ, ENNReal.ofReal ε ∂π) = ENNReal.ofReal ε := by
    dsimp only [π]
    rw [lintegral_const, measure_univ, mul_one]
  refine hc.ge.trans (lintegral_mono fun p => ?_)
  obtain ⟨k,hk⟩ := hf p
  exact hk.le.trans (Finset.single_le_sum (f := fun j => F j p)
    (fun _ _ => zero_le) (Finset.mem_univ k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Height
end
