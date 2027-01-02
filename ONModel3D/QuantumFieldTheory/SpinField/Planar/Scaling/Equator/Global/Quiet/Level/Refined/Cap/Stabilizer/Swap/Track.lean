module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Lines
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Twin

/-! Matching the strips only needs their readings on the annulus. There the two coordinates are related by the exact inversion. -/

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

variable {σ : Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H} {U : Motion H}
    {V A B : Set ℂ} {c d : ℂ} {b i o a m u : ℝ} {k : ℕ}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ} {h : Strips (Finset ι)} {h' : Strips (Finset ι')}

local notation "φ" => circle c b
local notation "T" => ring c i o
local notation "E" => ball c b
local notation "X" => ball c i
local notation "Y" => ball c o

theorem Exact.below (w : Exact u m D c b σ d h)
    (hn : Narrow b i o) (hm : 0 < m)
    (e : Resolves (envelope u) D (layer (envelope u) c b σ d (k*m))) (A : Set ℂ) :
    h.below k (index (envelope u) D A) =
      index (envelope u) D (A ∩ layer (envelope u) c b σ d (k*m)) := by
  rw [Cell.index_inter e]
  ext l
  rw [Strips.below,Finset.mem_filter,Finset.mem_inter]
  refine and_congr_right fun hl => ?_
  have hx := (w.mark hn.positive hn.small hm e).actual l (alive hl)
  simpa only [Strips.below,Finset.mem_filter,Finset.mem_univ,true_and] using hx

theorem image_layer (hn : Narrow b i o) (ha : A ⊆ T) (hv : A ⊆ V) (hv' : φ '' A ⊆ V)
    (hd : Section.Axis d) (r : ℝ) :
    φ '' (A ∩ layer V c b true d r) = (φ '' A) ∩ layer V c b false d r := by
  have he (z) (hz : z ∈ A) : label c b true d z = label c b false d (φ z) := by
    rw [hn.actual (ha hz) hd,hn.actual (hn.image_mem (ha hz)) hd]
    rfl
  ext z
  constructor
  · rintro ⟨x,⟨hx,_,hh⟩,rfl⟩
    have hp := mem_image_of_mem φ hx
    exact ⟨hp,hv' hp,show label c b false d (φ x) < r from (he x hx) ▸ hh⟩
  rintro ⟨⟨x,hx,rfl⟩,_,hh⟩
  exact ⟨x,⟨hx,hv hx,show label c b true d x < r from (he x hx).symm ▸ hh⟩,rfl⟩

theorem track (hn : Narrow b i o) (hm : 0 < m)
    (q : Rays (envelope u) D c b true m) (q' : Rays (envelope u) D' c b false m)
    (hd : Section.Axis d) :
    Tracks (Pairs (envelope u) D D' φ T) (row u m D c b true d) (row u m D' c b false d) := by
  refine ⟨rfl,?_⟩
  rintro _ _ ⟨A,ha,f,f',rfl,rfl⟩ k
  have e := q d hd k
  have e' := q' d hd k
  have w := exact_row hn.positive hn.small hm u D c true d
  have w' := exact_row hn.positive hn.small hm u D' c false d
  rw [w.below hn hm e,w'.below hn hm e']
  refine ⟨_,inter_subset_left.trans ha,f.inter e,?_,rfl,?_⟩
  · rw [image_layer hn ha f.inside f'.inside hd]; exact f'.inter e'
  rw [image_layer hn ha f.inside f'.inside hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
