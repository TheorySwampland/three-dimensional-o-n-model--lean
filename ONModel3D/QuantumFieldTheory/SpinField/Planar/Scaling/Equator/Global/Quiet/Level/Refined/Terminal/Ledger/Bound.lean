module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Ledger.Bank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Ledger.Limits
import Mathlib.Tactic.Linarith

/-! Cancel the global relative entropy before charging the three far terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger

open Set Metric Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Remote (Fees)
open scoped Pointwise ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W V : Set ℂ} {q q' s y z ε : ℝ}

local notation "𝓜" => planeNet G.net

theorem bound (b : Bank G x) (hw : W ⊆ ball 0 10) (hi : F ⊆ E)
    (actual : Limits 𝓜 x V W F E q) (vacuum : Limits 𝓜 G.vacuum V W F E q')
    (hr : |2*(y-z)-offset 𝓜 x G.vacuum V W F E| ≤ ε) :
    |(y-amount G x E) - (z-amount G x F)| ≤
      ε + 3*(q+q') + (balance G x W E - balance G x W F) := by
  have hh := (abs_nonneg _).trans hr
  obtain ⟨h₁,h₂⟩ := b.parts hw hi
  obtain ⟨⟨a₁,a₂⟩,⟨a₃,a₄⟩,⟨a₅,a₆⟩⟩ := actual
  obtain ⟨⟨b₁,b₂⟩,⟨b₃,b₄⟩,⟨b₅,b₆⟩⟩ := vacuum
  unfold balance
  unfold amount at h₁ h₂ ⊢
  rw [offset,Terminal.change,Terminal.change,abs_le] at hr
  rw [abs_le]
  constructor <;> linarith only [hh,h₁,h₂,hr,a₁,a₂,a₃,a₄,a₅,a₆,b₁,b₂,b₃,b₄,b₅,b₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Ledger
end
