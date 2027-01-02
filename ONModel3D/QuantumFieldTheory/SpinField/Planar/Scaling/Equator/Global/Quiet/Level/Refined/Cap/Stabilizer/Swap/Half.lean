module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Match

/-! On the two meshes, the lower annular segment on one side pairs with the upper segment on the other. This is an equality of resolved regions and their cell indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric
open Corner (circle)
open Cap.Window (ring)
open Refined.Valuation (Grid Strips)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ} {h : Strips (Finset ι)} {h' : Strips (Finset ι')}

local notation "φ" => circle c b
local notation "T" => ring c i o
local notation "E" => ball c b
local notation "X" => ball c i
local notation "Y" => ball c o

theorem halves (hn : Narrow b i o) (hi : Resolves V D X) (he : Resolves V D E)
    (ho : Resolves V D Y) (hi' : Resolves V D' X) (he' : Resolves V D' E)
    (ho' : Resolves V D' Y) :
    Pairs V D D' φ T (index V D E \ index V D X) (index V D' Y \ index V D' E) ∧
    Pairs V D D' φ T (index V D Y \ index V D E) (index V D' E \ index V D' X) := by
  have hl : ring c i b ⊆ T := sdiff_subset_sdiff (ball_subset_ball hn.upper.le) Subset.rfl
  have hu : ring c b o ⊆ T := sdiff_subset_sdiff Subset.rfl
    (closure_mono (ball_subset_ball hn.lower.le))
  have hf : φ '' ring c b o = ring c i b :=
    flip_ring hn.positive hn.positive hn.outside hn.inside hn.product (sq b).symm
  constructor
  · refine ⟨ring c i b,hl,he.sdiff hi,?_,(Cell.index_sdiff hi E).symm,?_⟩
    · rw [hn.exchange]; exact ho'.sdiff he'
    rw [hn.exchange,ring,Cell.index_sdiff he']
  refine ⟨ring c b o,hu,ho.sdiff he,?_,(Cell.index_sdiff he Y).symm,?_⟩
  · rw [hf]; exact he'.sdiff hi'
  rw [hf,ring,Cell.index_sdiff hi']

open Refined.Refinement (restrict ignores_restrict)
open Refined.Valuation (edge four)

theorem trim (hn : Narrow b i o) (hi : Resolves V D X)
    (p : Grid (Finset ι)) (f : Finset (Finset ι) → ℝ) :
    let g := p.energy (restrict (index V D T) f)
    edge g (index V D E) =
      four g ∅ (index V D E \ index V D X) (index V D Y \ index V D E) := by
  have hh := ignores_restrict (index V D T) f
  rw [ring,Cell.index_sdiff hi] at hh
  have h₁ := Cell.index_mono (A := V) (D := D) (ball_subset_ball hn.lower.le (x := c))
  have h₂ := Cell.index_mono (A := V) (D := D) (ball_subset_ball hn.upper.le (x := c))
  dsimp only
  rw [ring,Cell.index_sdiff hi]
  exact Restricted.edge_eq_of hh p h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
