module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Overlap

/-! The conditional law given the spins on and behind a mirror, for the infinite volume. See
non-gaussianity/positive/prune.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report ProbabilityTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {S : Finset Site}

instance standard_configuration : StandardBorelSpace (SpinConfiguration N) :=
  inferInstance

theorem past_le (p : ℤ) : past N p ≤ (inferInstance : MeasurableSpace (SpinConfiguration N)) :=
  fun _ h => h.1

theorem past_mirror (ν : ProbabilityMeasure (SpinConfiguration N)) (p : ℤ) :
    Past (past N p) ν.toMeasure (condExpKernel ν.toMeasure (past N p)) :=
  exists_past ν.toMeasure (past_le p)

/-- The amplitudes on and behind the mirror are known in the past. -/
theorem signal_past {p : ℤ} (x : ↥S) (hx : x.val 0 ≤ p) :
    Measurable[past N p] (signal i j S x) := fun B hB =>
  ⟨(continuous_amp i j x.val).measurable hB, fun σ τ he => by
    have h1 : signal i j S x σ = signal i j S x τ := by simp only [signal, amp, he x.val hx]
    simp only [Set.mem_preimage, h1]⟩

theorem predict_expected {R : ℕ} {I : Type} (vec : I → ↥S → ℝ) (p : ℤ) (a : I)
    (h : Integrable (coarse i j ν R vec a) ν.toMeasure) :
    predict i j ν R vec p a =ᵐ[ν.toMeasure]
      expected (condExpKernel ν.toMeasure (past N p)) (coarse i j ν R vec) a :=
  condExp_ae_eq_integral_condExpKernel (past_le p) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
