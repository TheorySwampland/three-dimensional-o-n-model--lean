module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition

/-! A sphere spin for each auxiliary sign. Its transverse coordinates
are penalized, and its only interaction is along the empty axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open MeasureTheory ExternalField

variable {N : ℕ+} {K : Type} [Fintype K]

def pin (a : Fin N) (R : ℝ) (s : Spin N) : ℝ :=
  -R * ∑ j ∈ Finset.univ.erase a, (s.val j)^2

def z (a : Fin N) (R u : ℝ) : ℝ :=
  ∫ s : Spin N, Real.exp (pin a R s + u * s.val a) ∂sphereLaw N

def lift (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (R : ℝ) (σ : (↥Λ ⊕ K) → Spin N) : ℝ :=
  ExternalField.action β Λ w 0 (σ ∘ Sum.inl) +
    ∑ k, (pin a R (σ (.inr k)) +
      LeeYang.projection (J k) a (σ ∘ Sum.inl) * (σ (.inr k)).val a)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
end
