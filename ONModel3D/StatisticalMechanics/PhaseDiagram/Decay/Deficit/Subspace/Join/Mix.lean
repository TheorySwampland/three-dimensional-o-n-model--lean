module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Band.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.First.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Result

/-! Assembly of the mixed tensor and its zero-field and posterior corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Terminal

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b c d C : ℝ} {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {P : Basis M k b} {E F : (SpinConfiguration N → ℝ) → ℝ}

/-- A common price per exceptional slot for the mixed vector and both
kinds of correction. -/
def price (c d C : ℝ) : ℝ := max c (max d C)

theorem common_price (hr : 1 ≤ r) {a c d : ℝ} (h : c ≤ d) (t : ℕ) :
    (r:ℝ)^(a+c*t) ≤ (r:ℝ)^(a+d*t) :=
  exp_mono hr (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))

theorem mix (hE : Expectation E) (hF : Expectation F)
    (hm : Mixed (P.reading (signalAt i j ν R))
      (bundle A R r p (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R)))
      E F r c)
    (h₁ : First i j ν P E d) (h₂ : Second i j ν P) (h₃ : Higher i j ν P C) :
    Mix i j ν A R r p (price c d C) E F (P.projected (signalAt i j ν R)) := by
  have hc : c ≤ price c d C := le_max_left _ _
  have hd : d ≤ price c d C := le_max_of_le_right (le_max_left _ _)
  have hC : C ≤ price c d C := le_max_of_le_right (le_max_right _ _)
  have hr := M.scales.r_pos
  refine ⟨?_, h₁.ordinary, h₂ E, h₃.top E, h₃.third E, ?_, ?_⟩
  · intro n _ hn T
    have hQ := signal_bound i j ν R
    exact (mixed_area P.coordinates M.whole_cover hE hF (P.reading_bounded hQ) hQ
      hm hn T).trans (mul_le_mul_of_nonneg_left (common_price hr hc _) (by positivity))
  · intro n hn hn' T hT
    by_cases he : n = 1
    · subst n
      exact (h₁.far T hT).trans (exp_mono hr
        (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)))
    exact (h₃.far E n (by omega) hn' T hT).trans (exp_mono hr
      (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)))
  · intro n hn hn' T
    exact (h₃.high E n hn hn' T).trans (common_price hr hC _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
