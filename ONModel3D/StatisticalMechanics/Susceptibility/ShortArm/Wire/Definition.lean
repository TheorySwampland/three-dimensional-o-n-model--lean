module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Graph
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius

/-! Each exterior component that carries a free sign contributes the
logarithm of a cosh of its field on the inner sites. The pinned signs
contribute to the ordinary field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire

open ExternalField
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {Λ : Finset Site} {I K : Type} [Fintype I] [Fintype K]

def extra (a : Fin N) (J : K → I → ℝ) (σ : I → Spin N) :=
  ∑ k, Real.log (Real.cosh (LeeYang.projection (J k) a σ))

def action (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (σ : Pattern N Λ) : ℝ :=
  ExternalField.action β Λ w 0 σ + extra a J σ

def pair (H : (I → Spin N) → ℝ) (a : Fin N) (x y : I) : ℝ :=
  LeeYang.mean H fun σ => (σ x).val a * (σ y).val a

def wall (r : ℕ) : Finset Site := (box r).filter fun x => rad x = r

def face (r : ℕ) : Finset ↥(box r) := Finset.univ.filter fun x => rad x.val = r

/-- Only the last layer sees the exterior fields. -/
structure Data (β : ℝ) (a j : Fin N) (h : ℝ) (r : ℕ) (w : Profile N)
    (J : K → ↥(box r) → ℝ) : Prop where
  empty : ∀ x, w x a = 0
  field : ∀ x ∈ box r, ∀ i, |w x i - axial j h x i| ≤ 6*β
  inner : ∀ x ∈ box r, rad x < r → w x = axial j h x
  nonneg : ∀ k x, 0 ≤ J k x
  bound : ∀ x, ∑ k, J k x ≤ 6*β
  support : ∀ k x, rad x.val < r → J k x = 0

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire
end
