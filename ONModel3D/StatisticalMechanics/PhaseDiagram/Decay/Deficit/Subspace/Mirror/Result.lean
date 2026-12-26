module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mirror.Surface

/-! Passing from the mirror estimate to the conditional mixed vector on a band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open MeasureTheory Filter Finset

/-- The finite-dimensional end of slow/subspace.md. The scalar test on each
layer uses just the independently chosen L, which also controls the two raw
moments of the two vectors. -/
theorem low_band (L : ℕ) (hL : 1 ≤ L) :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ+} {β A ε b C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {i j : Fin N} {R k K f : ℕ} {p : ℤ} {M : Mesh A R r p ε} {a : ℤ → ℝ} {P : Basis M k b}
      {T : Finset (Fin f)} {l : Fin f → Fin M.B} (D : Band M k b T l),
      Threshold.BoundaryState β ν → Shift K b a → 1 ≤ C → Reflected i j ν P K a L C →
      CoarseMoment ν.toMeasure (P.forward (signalAt i j ν R)) r L →
      FineMoment ν.toMeasure (D.table i j ν) r L →
      f ≤ 2*r → ∀ c ≤ 2*r,
        energyNorm ν.toMeasure (draw ν p) (P.reading (signalAt i j ν R)) (D.table i j ν) c ≤
          (r:ℝ)^score r c f (extra A C * T.card) 0.0001 := by
  filter_upwards [polynomial L hL] with r hp N β A ε b C ν i j R k K f p M a P T l D
    h ha hC hP hU hG hf c hc
  have hu (v) : Front p (P.forward (signalAt i j ν R) v) :=
    ⟨P.forward_continuous _, P.forward_support _⟩
  have hh : Front p (P.shift i j ν K a) := ⟨Mirror.correction_continuous, P.shift_support⟩
  have hz : 0 ≤ extra A C * T.card := by
    have h₁ : 0 ≤ A+2 := by linarith [M.scales.large]
    have h₂ := zero_le_one.trans hC
    unfold extra
    positivity
  rw [energyNorm, integral_congr_ae (P.energy_eq (i := i) (j := j) _ c)]
  exact hp h hu D.front hh hz hU hG (hP.powers ha hC D hf) hc hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
