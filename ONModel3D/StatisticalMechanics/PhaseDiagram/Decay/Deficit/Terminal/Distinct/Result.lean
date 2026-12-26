module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Estimate

/-! The marked projected estimate of slow/translate.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Report Deficit.Subspace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- An arbitrary marked slot gains the square root of its relative normal width.
The same exception covers every slot, interval, rectangle and time of the segment. -/
theorem translation (h : Setting β ν i j) : Translation i j ν := by
  intro A hA B _ C hC M hM
  let n := ⌈B+M+4⌉₊
  have hn : B+M+4 ≤ n := Nat.le_ceil _
  refine ⟨C + (A + ((2*n+5:ℕ):ℝ) + 6),?_,2,?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) (2*n+5)]
  intro r hr R s w p hh _ hf K b P ζ hs
  have hq := hs.signal.regular ν.toMeasure
  refine (Distinct.all_price h hr hf hM hn P hq p).imp ?_
  intro ξ hξ l hl
  have hc (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2*r) (m : ℕ) (hm : m ≤ r) :=
    hξ k hk hk' m hm l (hl.trans hs.stop)
  have he := Distinct.after_prices h hs hl hc
  have hg := Distinct.passing_prices h hs hl hc
  exact fun hp => Distinct.of_highest hh hC hp fun _ =>
    Distinct.highest h hh he hq hs.toWeight hg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
