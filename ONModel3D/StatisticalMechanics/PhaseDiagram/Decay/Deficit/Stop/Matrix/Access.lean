module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Improve

/-! Uniform positive constants for the provisional majorants and drift bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Filter Ladder Report Finset Endpoint


variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {K J R m n : ℕ} {κ A s w : ℝ} {P : Protocol ↥(slab s w R) K}
  {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {E : Setup 𝒯 g m (pairRadius κ n)} {S : Low.Stop E.board.T}
  {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ}
  {p δ d D C B X l ζ C₀ a H : ℝ}

/-- The constant for the current majorants is fixed before the scale or the number
of observations. The same constant works for the full heat bound. -/
def Access (a C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {p δ B t : ℝ}
    {f : ℕ → Record K → Prop} {hp : 0 < p} {ht : 0 < t},
    Board.Ready (P := P) S f a δ → 1 ≤ p → 0 ≤ δ → 1 ≤ B →
    ((P.price f a S).tests hp δ ht).Bounded S.chance.tree B →
      Majorants S P.Q P.site P.m J P.Λ p δ B C

theorem access (a : ℝ) (ha : 0 ≤ a) : ∃ C ≥ 3, Access a C := by
  obtain ⟨c,_,h⟩ := Board.majorants a ha
  refine ⟨max c 3,le_max_right _ _,
    fun {Ω} _ {μ s w K J R P S p δ B t f hp ht} hs hp' hδ hB hw I => ?_⟩
  obtain ⟨M,hM,h₁,h₂⟩ := h hs hp' hδ hB hw I
  exact ⟨M,hM,h₁,h₂.mono (zero_le_one.trans hB) (le_max_left _ _)⟩

def DriftCost (H : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T}
    {act : ℕ → Record K → Prop} {p δ B ζ e C₀ : ℝ},
    Board.AtStop (P := P) S act → 0 < p → 0 ≤ B → e ≤ 1 →
    DriftBound S P.Q P.site P.m J P.Λ act p δ B e ζ C₀ → P.Drift S act p δ B H

omit [Fintype ι] in
theorem enlarge_heat (hB : 1 ≤ B) (hC : 3 ≤ C)
    (h : HeatBound S E.board.Q P.site m J E.board.Λ p δ B 3) :
    HeatBound S E.board.Q P.site m J E.board.Λ p δ B C :=
  fun I I' => (h I I').mono (zero_le_one.trans hB) hC

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
