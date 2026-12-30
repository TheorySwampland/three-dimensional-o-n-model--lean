module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Pair

/-! Uniform bound on a finite family of transverse charts inside
spherical neighborhoods. The ratio of the frame radius to the
distinguished separation has only an upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge

open Set Real Metric
open Strong.Opening (frameCharge)
open UniqueCFT.Entropy.PulseWord.Algebra (join)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x : H}
    {N V R : Set ℂ} {c : ℂ} {u : Circle} {s d C K b β : ℝ} {k : ℕ}

local notation "𝓜" => planeNet G.net

open Filter

def Regional (G : Ground H) : Prop :=
  ∀ β : ℝ, 0 < β → ∀ k : ℕ, ∃ B : ℝ, 1 ≤ B ∧
    ∀ (N : Set ℂ) (c : ℂ) (d : ℝ), Read.Cut.Chart N c d β k →
    ∀ V R : Set ℂ, IsOpen V → V ⊆ closedBall c (d/4) → Disjoint N V →
      IsOpen R → DualAt (planeNet G.net) R → ball c (2*d) ⊆ R →
      let P := planeNet G.net (N ∩ ball c d)
      Read.SlitBound (planeNet G.net R) G.vacuum P
        (join P (planeNet G.net (ball c d)).commutant) (planeNet G.net V) B

def Measures (x : H) (M : Set ℂ → VonNeumannAlgebra H) (K b β : ℝ) (k : ℕ) (C : ℝ) : Prop :=
  ∀ {N : Set ℂ} {c : ℂ} {d : ℝ} {V : Set ℂ},
    ‖c‖ ≤ 4 → d ≤ K*b → Nonempty (Read.Cut.Chart N c d β k) →
    IsOpen V → V ⊆ closedBall c (d/4) → Disjoint N V →
      frameCharge x M N (ball c d) V ≤ ENNReal.ofReal C

def Priced (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ K β : ℝ, 0 < K → 0 < β → ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ᶠ T : ℝ in atTop,
      let m := T^(1/(3-Δ))
      let b := m^(-τ)
      Measures (ξ T) (planeNet G.net) K b β k (C*(m*b)^36)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Edge
end
