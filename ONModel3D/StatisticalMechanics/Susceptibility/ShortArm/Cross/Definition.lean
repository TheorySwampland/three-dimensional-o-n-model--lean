module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition
public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! Crossing bonds of a translated cube. The exterior neighbors contribute
their transverse coordinates to the site field and their absolute axial
coordinates to the couplings with the component signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross

open ExternalField (Profile axial)
open Directional (adjacent)
open Cut (cube)

variable {N : ℕ+} {Λ : Finset Site}

def crossing (β : ℝ) (a : Fin N) (U : Finset Site) (σ : Pattern N Λ) : ℝ :=
  β * ∑ x ∈ U, Flag.axis a σ x * ∑ y ∈ adjacent x ∩ (Λ \ U), Flag.axis a σ y

def neighbors (Λ : Finset Site) (z : Site) (r : ℕ) (x : Site) : Finset Site :=
  adjacent (z+x) ∩ (Λ \ cube z r)

def full (β : ℝ) (j : Fin N) (h : ℝ) (z : Site) (r : ℕ) (σ : Pattern N Λ) : Profile N :=
  fun x k => axial j h x k + β * ∑ y ∈ neighbors Λ z r x, Flag.axis k σ y

def profile (β : ℝ) (a j : Fin N) (h : ℝ) (z : Site) (r : ℕ) (σ : Pattern N Λ) : Profile N :=
  Cut.strip a (full β j h z r σ)

def part (a : Fin N) (rep : ↥Λ → ↥Λ) (σ : Pattern N Λ) (k : ↥Λ) (y : Site) : ℝ :=
  if hy : y ∈ Λ then if k = rep ⟨y,hy⟩ then |Flag.axis a σ y| else 0 else 0

def coupling (β : ℝ) (a : Fin N) (z : Site) (r : ℕ) (rep : ↥Λ → ↥Λ)
    (σ : Pattern N Λ) (k : ↥Λ) (x : ↥(box r)) : ℝ :=
  β * ∑ y ∈ neighbors Λ z r x.val, part a rep σ k y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross
end
