module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Basic
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Product
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Count

/-! Average a test of all the internal marks, optionally multiplying
by a nonnegative function of the exterior spin data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm

open MeasureTheory ExternalField
open ShortArm.Flag (Bond bonds)

variable {N : ℕ+} {Λ : Finset Site}

def score (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (ψ : Pattern N Λ → ℝ) (F : Finset Bond → ℝ) :=
  ∫ σ, ψ σ * Flag.test β a Λ F σ * Real.exp (action β Λ w 0 σ) ∂LeeYang.prior ↥Λ N

namespace Score

def record (B D : Finset Bond) (A : Finset Bond) : ℝ :=
  if A ∩ B = D then 1 else 0

def average (β : ℝ) (a : Fin N) (R : ℕ) (w : Profile N) (t : ℕ) :=
  LeeYang.mean (action β (box R) w 0) (Flag.test β a (box R) (Cut.count R t))

def Decay (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ w : Profile N, (∀ x, PhaseDiagram.Decay.Radial.rad x < n^8 →
    w x = axial j h x) → average β a (n^8) w (2*n+1) ≤ 1/(n:ℝ)

end Score
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm
end
