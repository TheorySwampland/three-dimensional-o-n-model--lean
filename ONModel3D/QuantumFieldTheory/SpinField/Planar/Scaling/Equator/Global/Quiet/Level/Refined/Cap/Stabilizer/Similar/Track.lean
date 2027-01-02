module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Track
import Mathlib.Tactic.Ring

/-! The two charts have matching strip endpoints and all cuts of each strip are paired by the same similarity. -/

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

open Swap (Rays row exact_row)

theorem track (hα : 0 < α) (hu : α*b < 2) (hn : Narrow b i o) (hm : 0 < m)
    (q : Rays (envelope u) D c b false m)
    (q' : Rays (envelope u) D' 0 (α*b) false (α*m)) (hd : Section.Axis d) :
    Tracks (Pairs (envelope u) D D' φ T) (row u m D c b false d)
      (row u (α*m) D' 0 (α*b) false d) := by
  refine ⟨?_,?_⟩
  · change ⌊Swap.upper b/m⌋₊ = ⌊Swap.upper (α*b)/(α*m)⌋₊
    rw [show Swap.upper (α*b) = α*Swap.upper b by unfold Swap.upper; ring,
      mul_div_mul_left _ _ hα.ne']
  rintro _ _ ⟨A,ha,f,f',rfl,rfl⟩ k
  have e := q d hd k
  have e' := q' d hd k
  have hn' := narrow hα hu hn
  have hm' := mul_pos hα hm
  have w := exact_row hn.positive hn.small hm u D c false d
  have w' := exact_row hn'.positive hn'.small hm' u D' 0 false d
  rw [w.below hn hm e,w'.below hn' hm' e']
  have he := image_layer hα hu hn ha f.inside f'.inside hd ((k:ℝ)*m)
  rw [show α*((k:ℝ)*m) = (k:ℝ)*(α*m) by ring] at he
  refine ⟨_,inter_subset_left.trans ha,f.inter e,?_,rfl,?_⟩
  · rw [he]; exact f'.inter e'
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
