module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict.Block

/-! Local depth bounds for the two-label component in deficit-mirror.md L12. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict

open Finset MeasureTheory


variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {g' W' B' : ℕ}

theorem result (h : A.Good g W R k K ε b)
    (hd : #D = 2) (ho : ∀ a ∈ D, a ∉ A.except n)
    (_hg : g ≤ g') (_hw : W' ≤ W)
    (hs : ∀ a ∈ D, g' ≤ Position.depth A r a ∧ Position.depth A r a ≤ W') :
    ∃ B' : ℕ, ∃ A' : Layout B' f, ∃ r' : Fin n → Fin B',
      A'.Good g' W' R k K ε b ∧ (∀ a ∈ D, a ∉ A'.except n) ∧
      A.block i j ν R K r D = A'.block i j ν R K r' D := by
  obtain ⟨B',⟨J⟩⟩ := select (card_pos.mp (by omega : 0 < #D)) hs
  exact ⟨B',J.layout,J.index ∘ r,J.good h ho,by simp [Layout.except,Selection.layout],
    J.block_eq⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict
end
