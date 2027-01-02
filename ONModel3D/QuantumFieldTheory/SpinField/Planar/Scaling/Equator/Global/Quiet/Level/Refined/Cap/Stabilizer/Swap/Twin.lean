module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Actor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move

/-! The reflected chart acts on every resolved part of the annulus. Its domain is disjoint from the pole even after closure. -/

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

theorem remove (hn : Narrow b i o) (ha : A ⊆ T) (B : Set ℂ) :
    φ '' (B \ closure A) = φ '' B \ closure (φ '' A) := by
  have hv : Function.Involutive φ := Disk.circle_twice c hn.positive
  rw [image_sdiff hv.injective]
  refine congrArg (fun F => φ '' B \ F)
    (image_closure_of_isCompact (isBounded_ball.subset (ha.trans sdiff_subset)).isCompact_closure ?_)
  intro z hz
  have he : z ≠ c := fun h => away hn.inside (closure_mono ha (h ▸ hz))
  rw [inverse]
  exact (continuousAt_const.inversion continuousAt_const continuousAt_id he).continuousWithinAt

theorem twins (hn : Narrow b i o) (hm : Actor M Ω U c b)
    (w : Cell.Chart M V D) (w' : Cell.Chart M V D') (e : Resolves V D T)
    (e' : Resolves V D' T) :
    Twins (Pairs V D D' φ T) U (algebra M V D) (algebra M V D') (index V D T) (index V D' T) := by
  constructor
  · exact ⟨∅,empty_subset _,(Section.empty V D).resolves,by rw [image_empty]; exact
      (Section.empty V D').resolves,Cell.index_empty.symm,by rw [image_empty,Cell.index_empty]⟩
  · exact ⟨T,Subset.rfl,e,by rw [hn.fixed]; exact e',rfl,by rw [hn.fixed]⟩
  · rintro _ _ ⟨A,ha,_,_,rfl,rfl⟩
    exact ⟨Cell.index_mono ha,Cell.index_mono (show φ '' A ⊆ T from
      by
        have h : φ '' A ⊆ φ '' T := image_mono ha
        rwa [hn.fixed] at h)⟩
  · rintro _ _ _ _ ⟨A,ha,f,f',rfl,rfl⟩ ⟨B,hb,g,g',rfl,rfl⟩
    refine ⟨A \ closure B,sdiff_subset.trans ha,f.sdiff g,?_,(Cell.index_sdiff g A).symm,?_⟩
    · rw [remove hn hb]; exact f'.sdiff g'
    rw [remove hn hb,Cell.index_sdiff g']
  · rintro _ _ _ _ ⟨A,ha,f,f',rfl,rfl⟩ ⟨B,hb,g,g',rfl,rfl⟩
    refine ⟨A ∪ B,union_subset ha hb,f.union g,?_,(Cell.index_union ..).symm,?_⟩
    · rw [image_union]; exact f'.union g'
    rw [image_union,Cell.index_union]
  rintro _ _ ⟨A,ha,f,f',rfl,rfl⟩
  rw [f.algebra_eq w,f'.algebra_eq w',hm.2 A f.opened (fun h => hn.avoids (ha h))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
