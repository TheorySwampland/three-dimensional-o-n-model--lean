module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Twins

/-! A rotation of the marked window transports resolved subsets
and the fixed outer correction. Fine tiles of the two charts need
not correspond individually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (tile anchor anchor_mem envelope Resolves index algebra)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant)
open Corner.Shape (reading_fixed)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {φ : ℂ → ℂ} {A E V B C : Set ℂ} {U : Motion H}
    {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']
    {D : ι → Set ℂ} {D' : ι' → Set ℂ}

structure Transport (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H)
    (φ : ℂ → ℂ) (A : Set ℂ) (U : Motion H) : Prop where
  chart : OpenChart φ
  room : closure A ⊆ ball 0 4
  state : U x = x
  vacuum : U Ω = Ω
  read : ∀ B ⊆ A, IsOpen B → M (φ '' B) = conjugate U (M B)

def Pairs (V : Set ℂ) (D : ι → Set ℂ) (D' : ι' → Set ℂ) (φ : ℂ → ℂ) (A : Set ℂ)
    (S : Finset (Finset ι)) (T : Finset (Finset ι')) : Prop :=
  ∃ B ⊆ A, Resolves V D B ∧ Resolves V D' (φ '' B) ∧ S = index V D B ∧ T = index V D' (φ '' B)

namespace Transport

variable (h : Transport M x Ω φ A U)
include h

theorem remove (hb : B ⊆ A) (hc : C ⊆ A) :
    φ '' (B \ closure C) = φ '' B \ closure (φ '' C) := by
  rw [h.chart.closed C (hc.trans (subset_closure.trans h.room))]
  ext z
  constructor
  · rintro ⟨b,⟨h₁,h₂⟩,rfl⟩
    refine ⟨⟨_,h₁,rfl⟩,?_⟩
    rintro ⟨c,hc',hc''⟩
    have he := h.chart.injective (h.room (closure_mono hc hc'))
      (h.room (subset_closure (hb h₁))) hc''
    exact h₂ (he ▸ hc')
  rintro ⟨⟨b,hb',rfl⟩,hc'⟩
  exact ⟨b,⟨hb',fun he => hc' ⟨_,he,rfl⟩⟩,rfl⟩

theorem correction (hx : ‖x‖ = 1) (hv : ‖Ω‖ = 1) (ha : IsOpen A) (he : IsOpen E) (hi : E ⊆ A) :
    constant M x Ω (φ '' A) (φ '' E) = constant M x Ω A E := by
  have hm (y : H) (hy : ‖y‖ = 1) (hf : U y = y) :
      mutualInfo y (conjugate U (M A).commutant) (conjugate U (M E)) =
      mutualInfo y (M A).commutant (M E) := by
    simpa only [hf] using mutualInfo_conjugate U hy (M A).commutant (M E)
  rw [constant,constant,← h.remove Subset.rfl hi,h.read _ sdiff_subset (ha.sdiff isClosed_closure),
    h.read _ hi he,h.read _ Subset.rfl ha,fixed,fixed,conjugate_commutant,hm x hx h.state,
    hm Ω hv h.vacuum,reading_fixed U h.state h.vacuum,reading_fixed U h.state h.vacuum,
    reading_fixed U h.state h.vacuum]

theorem twins (c : Cell.Chart M V D) (d : Cell.Chart M V D') (a : Resolves V D A)
    (a' : Resolves V D' (φ '' A)) :
    Twins (Pairs V D D' φ A) U (algebra M V D) (algebra M V D') (index V D A) (index V D' (φ '' A)) := by
  constructor
  · exact ⟨∅,empty_subset _,(Section.empty V D).resolves,by rw [image_empty]; exact (Section.empty V D').resolves,
      Cell.index_empty.symm,by rw [image_empty,Cell.index_empty]⟩
  · exact ⟨A,Subset.rfl,a,a',rfl,rfl⟩
  · rintro _ _ ⟨_,hb,_,_,rfl,rfl⟩
    exact ⟨Cell.index_mono hb,Cell.index_mono (image_mono hb)⟩
  · rintro _ _ _ _ ⟨B,hb,f,f',rfl,rfl⟩ ⟨C,hc,g,g',rfl,rfl⟩
    refine ⟨B \ closure C,sdiff_subset.trans hb,f.sdiff g,?_,(Cell.index_sdiff g B).symm,?_⟩
    · rw [h.remove hb hc]; exact f'.sdiff g'
    rw [h.remove hb hc,Cell.index_sdiff g']
  · rintro _ _ _ _ ⟨B,hb,f,f',rfl,rfl⟩ ⟨C,hc,g,g',rfl,rfl⟩
    refine ⟨B ∪ C,union_subset hb hc,f.union g,?_,(Cell.index_union ..).symm,?_⟩
    · rw [image_union]; exact f'.union g'
    rw [image_union,Cell.index_union]
  rintro _ _ ⟨B,hb,f,f',rfl,rfl⟩
  rw [f.algebra_eq c,f'.algebra_eq d,h.read B hb f.opened]

end Transport
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
