module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Estimate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Cut

/-! The matrix part of the simultaneous thresholds at the common stop. -/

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

/-- The contraction factor shared by all the interior tests. -/
def shrink (κ : ℝ) (n : ℕ) := (n:ℝ)^(-(κ/10000))

/-- The three implications supplied by the matrix thresholds. First use the current
majorants, then insert the bounds for the lower noise and for the drift in turn. -/
def Complete (E : Setup 𝒯 g m (pairRadius κ n)) (S : Low.Stop E.board.T)
    (act : ℕ → Record K → Prop) (γ : Fin K → Record K → ℝ)
    (a C p δ ζ C₀ : ℝ) : Prop :=
  let Q := E.board.Q
  let Λ := E.board.Λ
  ∃ W : Threshold (Price.Index R) K, W.cost (shrink κ n) ≤ fee n/4 ∧
    (∀ ξ, ¬ E.board.inside (fixed 𝒯) a δ (S.time ξ) ξ → ∃ α, W.level α ≤ W.X α ξ) ∧
    ∀ B ≥ (1:ℝ), W.Bounded S.chance.tree B →
      Majorants S Q P.site m J Λ p δ B C ∧
      (LowerBound S Q P.site m J Λ γ p δ B (radius κ n) →
        HeatBound S Q P.site m J Λ p δ B C ∧
        (DriftBound S Q P.site m J Λ act p δ B (radius κ n) ζ C₀ →
          W.Better S.chance.tree B (shrink κ n)))

/-- Uniform hypotheses on a protocol. Here `l` is any fixed upper bound on the
squared normalized gain times the number of phases. -/
def Prepared (n : ℕ) (κ A p δ d D l ζ C₀ c a C : ℝ) : Prop :=
  ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K J R m : ℕ} {s w : ℝ} {P : Protocol ↥(slab s w R) K}
    {ι : Type} [Fintype ι] {𝒯 : Test i j ν R (firstOrder κ n) J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ} {E : Setup 𝒯 g m (pairRadius κ n)}
    {act : ℕ → Record K → Prop} {γ : Fin K → Record K → ℝ} {z : ℝ},
    ∀ u : Guard P (signal i j _) ν.toMeasure (g K) z act,
      let S := u.system E.keep E.reg
      SettingAt E act γ δ d D l →
      (∀ k ξ, Schatten.live act k ξ → E.board.inside (fixed 𝒯) a δ k ξ) →
      (∀ x ω, |E.board.Q x ω| ≤ 1) →
      Many R J m (pairRadius κ n) l δ →
      w = thickness n →
      E.board.Start δ (startGain (firstOrder κ n) w c (pairRadius κ n)) →
      (∃ d', Cap.Static 𝒯 d' ((n:ℝ)^(-4:ℝ))) →
      Complete E S act γ a C p δ ζ C₀

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
