module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Twin

/-! The two resolved annular halves are carried to their corresponding halves, without exchanging the inside and outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar

open Set Metric
open Cap.Window (ring)
open Swap (Narrow)
open Refined.Cell (tile index Resolves algebra anchor anchor_mem envelope sheets wide)
open Refined.Congruence (Twins Tracks Pairs)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a a' α m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

local notation "T" => ring c i o
local notation "T'" => ring 0 (α*i) (α*o)
local notation "φ" => place α c

local notation "E" => ball c b
local notation "X" => ball c i
local notation "Y" => ball c o
local notation "E'" => ball 0 (α*b)
local notation "X'" => ball 0 (α*i)
local notation "Y'" => ball 0 (α*o)

theorem halves (hα : 0 < α) (hn : Narrow b i o)
    (hi : Resolves V D X) (he : Resolves V D E) (ho : Resolves V D Y)
    (hi' : Resolves V D' X') (he' : Resolves V D' E') (ho' : Resolves V D' Y') :
    Pairs V D D' φ T (index V D E \ index V D X) (index V D' E' \ index V D' X') ∧
    Pairs V D D' φ T (index V D Y \ index V D E) (index V D' Y' \ index V D' E') := by
  have hl : ring c i b ⊆ T := sdiff_subset_sdiff (ball_subset_ball hn.upper.le) Subset.rfl
  have hu : ring c b o ⊆ T := sdiff_subset_sdiff Subset.rfl
    (closure_mono (ball_subset_ball hn.lower.le))
  constructor
  · refine ⟨ring c i b,hl,he.sdiff hi,?_,(Cell.index_sdiff hi E).symm,?_⟩
    · rw [belt hα]; exact he'.sdiff hi'
    rw [belt hα,ring,Cell.index_sdiff hi']
  refine ⟨ring c b o,hu,ho.sdiff he,?_,(Cell.index_sdiff he Y).symm,?_⟩
  · rw [belt hα]; exact ho'.sdiff he'
  rw [belt hα,ring,Cell.index_sdiff he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
