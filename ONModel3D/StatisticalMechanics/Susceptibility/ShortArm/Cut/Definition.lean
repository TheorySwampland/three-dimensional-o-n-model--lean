module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip

/-! In a cut only the flags with both endpoints outside the observation
cube are fixed. All its incident edges are left to the inner law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut

open ExternalField (Profile axial action)
open PhaseDiagram.Decay.Radial (rad)
open FixedCenter.Large.Sign (Blind)
open ShortArm.Flag (Bond axis bonds)

variable {N : ℕ+} {Λ : Finset Site} {z : Site} {r : ℕ}

def cube (z : Site) (r : ℕ) := (box r).image (fun x => z + x)

def emb (hi : cube z r ⊆ Λ) (x : ↥(box r)) : ↥Λ :=
  ⟨z + x.val, hi (Finset.mem_image_of_mem _ x.property)⟩

def take (hi : cube z r ⊆ Λ) (σ : Pattern N Λ) : Pattern N (box r) :=
  fun x => σ (emb hi x)

def outer (Λ U : Finset Site) := bonds (Λ \ U)

def mass (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N) (B D : Finset Bond)
    (F : Pattern N Λ → ℝ) :=
  ∫ σ, F σ * Flag.weight β B (axis a σ) D * Real.exp (action β Λ w 0 σ)
    ∂LeeYang.prior ↥Λ N

def strip (a : Fin N) (w : Profile N) : Profile N :=
  fun x k => if k = a then 0 else w x k

def Away (U : Finset Site) (F : Pattern N Λ → ℝ) : Prop :=
  ∀ σ τ, (∀ x : ↥Λ, x.val ∉ U → σ x = τ x) → F σ = F τ

structure Factor (a : Fin N) (U : Finset Site) (F : Pattern N Λ → ℝ) : Prop where
  cont : Continuous F
  pos : ∀ σ, 0 ≤ F σ
  blind : Blind a F
  away : Away U F

open Classical in
def contacts (R r : ℕ) (D : Finset Bond) : ℕ :=
  ((Wire.wall (r+1)).filter fun x => Flag.hit D x (Wire.wall R)).card

def count (R t : ℕ) (A : Finset Bond) : ℝ :=
  ∑ x ∈ box t, Flag.arm x (Wire.wall R) A

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut
end
