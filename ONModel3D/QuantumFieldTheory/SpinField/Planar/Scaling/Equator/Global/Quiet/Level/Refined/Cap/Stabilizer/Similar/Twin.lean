module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Chart

/-! The two indexed annular algebras are paired on every resolved open subset. Only covariance of bounded open sets is needed. -/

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

theorem twins (hα : 0 < α) (hc : ∀ A, IsOpen A → Bornology.IsBounded A →
    conjugate U (M A) = N (φ '' A))
    (w : Cell.Chart M V D) (w' : Cell.Chart N V D') (e : Resolves V D T)
    (e' : Resolves V D' T') :
    Twins (Pairs V D D' φ T) U (algebra M V D) (algebra N V D') (index V D T) (index V D' T') := by
  constructor
  · exact ⟨∅,empty_subset _,(Section.empty V D).resolves,by rw [image_empty]; exact
      (Section.empty V D').resolves,Cell.index_empty.symm,by rw [image_empty,Cell.index_empty]⟩
  · exact ⟨T,Subset.rfl,e,by rw [belt hα]; exact e',rfl,by rw [belt hα]⟩
  · rintro _ _ ⟨A,ha,_,_,rfl,rfl⟩
    exact ⟨Cell.index_mono ha,Cell.index_mono (show φ '' A ⊆ T' from
      by rw [← belt hα c]; exact image_mono ha)⟩
  · rintro _ _ _ _ ⟨A,ha,f,f',rfl,rfl⟩ ⟨B,hb,g,g',rfl,rfl⟩
    refine ⟨A \ closure B,sdiff_subset.trans ha,f.sdiff g,?_,(Cell.index_sdiff g A).symm,?_⟩
    · rw [remove hα]; exact f'.sdiff g'
    rw [remove hα,Cell.index_sdiff g']
  · rintro _ _ _ _ ⟨A,ha,f,f',rfl,rfl⟩ ⟨B,hb,g,g',rfl,rfl⟩
    refine ⟨A ∪ B,union_subset ha hb,f.union g,?_,(Cell.index_union ..).symm,?_⟩
    · rw [image_union]; exact f'.union g'
    rw [image_union,Cell.index_union]
  rintro _ _ ⟨A,ha,f,f',rfl,rfl⟩
  rw [f.algebra_eq w,f'.algebra_eq w',
    hc A f.opened (isBounded_ball.subset (ha.trans sdiff_subset))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Similar
end
