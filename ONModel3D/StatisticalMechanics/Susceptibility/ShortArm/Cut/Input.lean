module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition

/-! Two consequences of averaging over exterior components. The first
applies when every exterior sign is free. The second only charges for
outside neighbours that have already reached the terminal shell. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut

open ExternalField (Profile axial)
open ShortArm.Flag (Bond)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {Λ : Finset Site}

def Inside (U : Finset Site) (F : Pattern N Λ → ℝ) : Prop :=
  ∀ σ τ, (∀ x : ↥Λ, x.val ∈ U → σ x = τ x) → F σ = F τ

def Free (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ (Λ : Finset Site) (z : Site) (r : ℕ) (hi : cube z r ⊆ Λ) (w : Profile N),
    (∀ x, w x a = 0) → (∀ x ∈ cube z r, w x = axial j h x) →
    ∀ D ⊆ outer Λ (cube z r), ∀ ψ : Pattern N Λ → ℝ, Factor a (cube z r) ψ →
    ∀ (F : Pattern N (box r) → ℝ) (c : ℝ), Continuous F →
    (∀ (K : Type) [Fintype K] (v : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r v J → LeeYang.mean (Wire.action β a (box r) v J) F ≤ c) →
    mass β a Λ w (outer Λ (cube z r)) D (fun σ => ψ σ * F (take hi σ)) ≤
      c * mass β a Λ w (outer Λ (cube z r)) D ψ

def Exchange (β : ℝ) (a : Fin N) : Prop :=
  ∀ (R r : ℕ), r < R → ∀ w : Profile N, (∀ x, rad x < R → w x a = 0) →
    ∀ D ⊆ outer (box R) (box r), ∃ ψ : Pattern N (box R) → ℝ,
      Factor a (box r) ψ ∧
      ∀ F : Pattern N (box R) → ℝ, Continuous F → Inside (box r) F → (∀ σ, 0 ≤ F σ) →
        let B := outer (box R) (box r)
        let c := Real.exp (12 * β * contacts R r D)
        let p := mass β a (box R) w B D F
        let q := mass β a (box R) (strip a w) B D (fun σ => ψ σ * F σ)
        p ≤ c*q ∧ q ≤ c*p

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut
