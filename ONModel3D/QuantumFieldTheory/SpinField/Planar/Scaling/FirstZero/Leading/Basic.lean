module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator

/-! The first positive imaginary zero is recorded by the reciprocal
of its squared height. Inserting zero also covers the case of no
positive imaginary zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Filter
open scoped Topology

def leading (f : ℂ → ℂ) : ℝ :=
  sSup (insert 0 {u : ℝ | 0 < u ∧ f (Complex.I / Real.sqrt u) = 0})

theorem first_eq_leading (μ : FieldLaw 2) (A : Source) :
    first μ A = leading (generator μ A) := rfl

theorem leading_nonneg (f : ℂ → ℂ) : 0 ≤ leading f :=
  Real.sSup_nonneg' ⟨0,Set.mem_insert _ _,le_rfl⟩

variable {f : ℂ → ℂ} {u a : ℝ}

theorem leading_le (ha : 0 ≤ a)
    (h : ∀ u : ℝ, 0 < u → f (Complex.I / Real.sqrt u) = 0 → u ≤ a) : leading f ≤ a := by
  refine csSup_le (Set.insert_nonempty _ _) fun u hu => ?_
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨hp,hz⟩
  · exact ha
  · exact h u hp hz

theorem exists_zero_of_lt_leading (ha : 0 ≤ a) (hl : a < leading f) :
    ∃ u : ℝ, a < u ∧ f (Complex.I / Real.sqrt u) = 0 := by
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty _ _) hl
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨_,hz⟩
  · exact (hu'.not_ge ha).elim
  · exact ⟨u,hu',hz⟩

theorem leading_bddAbove (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
    BddAbove (insert 0 {u : ℝ | 0 < u ∧ f (Complex.I / Real.sqrt u) = 0}) := by
  have ht : Tendsto (fun u : ℝ => Complex.I / Real.sqrt u) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero, div_eq_mul_inv]
      using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.ofReal.const_mul Complex.I
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hf.tendsto.comp ht).eventually_ne h0)
  refine ⟨max 0 M, fun u hu => ?_⟩
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨_,hz⟩
  · exact le_max_left _ _
  · exact (lt_of_not_ge fun h => hM u h hz).le.trans (le_max_right _ _)

theorem le_leading (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) (hu : 0 < u)
    (hz : f (Complex.I / Real.sqrt u) = 0) : u ≤ leading f :=
  le_csSup (leading_bddAbove hf h0) (Set.mem_insert_of_mem _ ⟨hu,hz⟩)

theorem leading_pos_iff (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) :
    0 < leading f ↔ ∃ u : ℝ, 0 < u ∧ f (Complex.I / Real.sqrt u) = 0 :=
  ⟨exists_zero_of_lt_leading le_rfl, fun ⟨_,hu,hz⟩ => hu.trans_le (le_leading hf h0 hu hz)⟩

theorem inv_sq_le_leading (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) {w : ℂ}
    (hw : w.re = 0) (hi : 0 < w.im) (hz : f w = 0) : (w.im⁻¹)^2 ≤ leading f := by
  refine le_leading hf h0 (by positivity) ?_
  rw [Real.sqrt_sq (inv_pos.mpr hi).le, Complex.ofReal_inv, div_inv_eq_mul,
    show Complex.I * (w.im : ℂ) = w by apply Complex.ext <;> simp [hw], hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
end
