module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Join.Test

/-! One unprojected test with an exponentially small failure probability and one auxiliary event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Finset Terminal Report Filter

variable {N : ℕ+} {β A ε b : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R r k : ℕ} {p : ℤ} {M : Mesh A R r p ε}

/-- The basis turns any successful screen of its coordinates into the
unprojected test at the original sites. -/
def Ready (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (P : Basis M k b) (B C : ℝ) : Prop :=
  ∀ {S : Finset Site} {K m a d : ℕ} {T : Protocol ↥S K} {step : ↥S × Fin m ≃ Fin K}
    {D δ : ℝ}, Short T step D R r p a d → Tested i j ν P T a d δ →
      Project i j ν T A δ B C R r p a d

/-- Simultaneous reconstruction at all times on the segment, including
the initial empty segment. -/
theorem ready (h : Setting β ν i j) (B : ℝ) :
    ∀ᶠ r : ℕ in atTop, ∀ {A ε b c e C : ℝ} {R k : ℕ} {p : ℤ} {M : Mesh A R r p ε}
      (P : Basis M k b), Average ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R))
        (bundle A R r p (state ν.toMeasure) (signalAt i j ν R) (P.projected (signalAt i j ν R)))
        r c → FirstUniform i j ν P (B+1) e → Second i j ν P → Higher i j ν P C →
        Ready i j ν P B (price c e C + 10) := by
  filter_upwards [transfer (B+1), Mix.projected, eventually_ge_atTop 2]
    with r ht hp hr A ε b c e C R k p M P hA h₁ h₂ h₃ S K m a d T step D δ hs hζ
  obtain ⟨ζ, hz, hm, hk, htotal, hpair⟩ := hζ
  have hh := screened h hs hz hm hk
  have hq := hh.signal.regular ν.toMeasure
  have hQ := signal_bound i j ν R
  have hU := P.reading_bounded hQ
  have hf := ht hA hU (fun f _ => bundle_bounded hQ (P.projected_bounded hQ) f)
    hh (draw_past ν p) (predict i j ν R P.onSites p) P.predict_eq
  have ho := h₁ hh.signal hh.stop hh.behind
  obtain ⟨bad, hb, hbad, hξ⟩ := hf.both ho hq
  refine ⟨ζ, bad, hz, hm, hk, htotal, hb, hbad.trans (double_failure hr B),
    fun ξ hn l hl hl' => ?_⟩
  have htest := hpair ξ l hl hl'
  rw [P.coarse_eq] at htest
  have hx := hξ ξ hn
  have hmix := hx.1 l hl' htest
  have hE := expectation_cond (P := T) (ξ := ξ) (l := l) hq
  have hF := expectation_screened (P := T) (ξ := ξ) (l := l) hq hh.toWeight
  refine hp (mix hE hF hmix (hx.2 l hl') h₂ h₃) (hF.linearOn hQ) ?_ ?_
  · simp only [mul_one]
    exact T.cond_le hq (fun ξ => (hh.toWeight.tame_test ξ).integrable) hh.le_one
  · simp only [mul_one]
    exact T.cond_nonneg hq hh.nonneg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
