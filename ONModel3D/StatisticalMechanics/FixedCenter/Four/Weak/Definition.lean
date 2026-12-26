module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Physical

/-! The transverse amplitudes in the first variation of a noisy weak-axis record.
The coefficients include the law of the record, as in center/weaker.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak

open MeasureTheory

variable {N : ℕ+} {T I : Type} [Fintype T] (S : Finset T)
  (ν : Measure (I → Spin N)) (ℓ : T → I) (b c d : Fin N) (w : T → ℝ)

def axis (ℓ : T → I) (c : Fin N) (σ : I → Spin N) (i : T) := (σ (ℓ i)).val c

def weighted (σ : I → Spin N) := ∑ k, w k * axis ℓ b σ k

def A (i : S) (ξ : S → ℝ) : ℝ :=
  ∫ σ, Noise.phi S (axis ℓ c σ) ξ * axis ℓ b σ i * weighted ℓ b w σ ∂ν

def Hstar (i j : S) (ξ : S → ℝ) : ℝ :=
  ∫ σ, Noise.phi S (axis ℓ c σ) ξ * axis ℓ b σ i * weighted ℓ b w σ *
    axis ℓ d σ i * axis ℓ d σ j ∂ν

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Weak
end
