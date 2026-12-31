module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Chain
import Mathlib.Tactic.Tauto

/-! Three nested cuts in one chart. The two separated increments
and the exterior term reduce to three ordinary gap informations.
All duality assumptions are on disks or the annuli between them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Valuation (observed rest)
open Refined.Parity (Exact Bounded outside outerInfo Opposite)
open Refined.Form (Triple)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H}

structure Nested (M : Finset ι → VonNeumannAlgebra H) (I S O : Finset ι) : Prop where
  lower : I ⊆ S
  upper : S ⊆ O
  core : Exact M I
  disk : Exact M S
  disk_out : Exact M Sᶜ
  hull_out : Exact M Oᶜ
  inner : truncateRail (M S) (M I) = M (S \ I)
  outer_out : Exact M (O \ S)ᶜ
  belt_out : Exact M (O \ I)ᶜ

namespace Nested

local notation "X" => S \ I
local notation "Y" => O \ S
local notation "V" => Oᶜ

variable (h : Nested M I S O)
include h

theorem parts :
    X ∪ I = S ∧ I ∪ X = S ∧ Y ∪ V = Sᶜ ∧ I ∪ V = (O \ I)ᶜ ∧
      I ∪ V ∪ X = (O \ S)ᶜ ∧ rest I V X = Y := by
  refine ⟨sdiff_union_of_subset h.lower,union_sdiff_of_subset h.lower,?_,?_,?_,?_⟩ <;>
    ext i <;> have h₁ : i ∈ I → i ∈ S := fun hi => h.lower hi <;>
    have h₂ : i ∈ S → i ∈ O := fun hi => h.upper hi <;>
    simp only [rest,mem_union,mem_compl,mem_sdiff] <;> tauto

theorem opposite (m : Parity.Bounded M Ω) :
    Opposite (M X) (outside M) (M I) (join (M Y) (M V)) ∧
      Opposite (join (M I) (outside M)) (M Y) (M V) (M X) := by
  obtain ⟨a,b,c,d,e,k⟩ := h.parts
  have hi : Disjoint X I := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj
  have hv : Disjoint I V := (disjoint_compl_right (a := O)).mono_left (h.lower.trans h.upper)
  have hx : Disjoint V X := (disjoint_compl_left (a := O)).mono_right
    ((sdiff_subset).trans h.upper)
  constructor
  · rw [← m.union,c]
    have de : (M S).commutant = join (outside M) (M Sᶜ) := by
      rw [← h.disk_out.dual,compl_compl]
    have hl := (Parity.Bounded.rest_pair hi).2.2.1
    rw [a] at hl
    constructor
    · rw [UniqueCFT.Entropy.PulseWord.Algebra.cap,← m.union,← m.union,union_assoc,union_comm Sᶜ,← union_assoc,a,union_compl,outside]
    · rw [UniqueCFT.Entropy.PulseWord.Algebra.cap,← m.union,a,de]
    · rw [← de,UniqueCFT.Entropy.PulseWord.Algebra.cap,← truncateRail_eq]
      exact h.inner
    rw [← m.union,hl]
    exact h.core
  rw [← k]
  exact m.opposite hv hi.symm hx h.core (by rw [d]; exact h.belt_out)
    (by rw [b]; exact h.disk) (by rw [e]; exact h.outer_out)

variable [TopologicalSpace.SeparableSpace H]

theorem eliminate (m : Parity.Bounded M Ω) (hx : ‖x‖ = 1)
    (hf : FiniteInfo x (M I) (M S).commutant)
    (hg : FiniteInfo x (M S) (M O).commutant) :
    (observed M x X I Sᶜ).toReal + (observed M x Y V X).toReal + outerInfo M x S =
      mutualInfo x (M I) (M S).commutant + mutualInfo x (M S) (M O).commutant -
        mutualInfo x (M I) (M O).commutant := by
  obtain ⟨_,b,c,_,_,_⟩ := h.parts
  have hi : Disjoint X I := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hi).2 hj
  have hv : Disjoint I V := (disjoint_compl_right (a := O)).mono_left (h.lower.trans h.upper)
  have hu : Disjoint X V := (disjoint_compl_right (a := O)).mono_left
    ((sdiff_subset).trans h.upper)
  have hw : Disjoint Y V := (disjoint_compl_right (a := O)).mono_left sdiff_subset
  have ha : Disjoint Sᶜ X := (disjoint_compl_left (a := S)).mono_right sdiff_subset
  have he : Disjoint Sᶜ I := (disjoint_compl_left (a := S)).mono_right h.lower
  have hr : Disjoint Y X := ha.mono_left (by rw [← c]; exact subset_union_left)
  have ha' : Triple (M X) (join (M Y) (M V)) (M I) := by
    rw [← m.union,c]
    exact m.triple hi ha.symm he.symm
  have hb' : Triple (outside M) (join (M Y) (M V)) (M I) := by
    rw [← m.union,c]
    exact ⟨m.exterior,m.matrix _,m.matrix _,m.apart _,m.apart _,m.local_comm he⟩
  have hc' : Triple (M I) (M X) (outside M) :=
    ⟨m.matrix _,m.matrix _,m.exterior,m.local_comm hi.symm,(m.apart _).symm,(m.apart _).symm⟩
  have h₁ : join (outside M) (M Sᶜ) = (M S).commutant := by
    rw [← h.disk_out.dual,compl_compl]
  have h₂ : join (outside M) (M V) = (M O).commutant := by
    rw [← h.hull_out.dual,compl_compl]
  have hz : Apart (M O).commutant (M S) := anti (m.mono h.upper)
  have hz' : Apart (M O).commutant (M I) := anti (m.mono (h.lower.trans h.upper))
  have ho := h.opposite m
  have ht := chain m.vacuum hx (m.test I) (m.test V)
    (m.triple hv hi.symm hu.symm) hc' ha' hb' (m.triple hw hr hu.symm)
    (m.apart _) ho.1 ho.2 (by rw [← m.union,c,h₁]; exact hf)
    (by rw [h₂,← m.union,b]; exact hg.swap hx hz.symm)
  rw [← m.union,c,← m.union,b,h₁,h₂] at ht
  rw [m.measured,m.measured,outerInfo,ht,mutual_swap hx hz,
    mutual_swap hx hz']

end Nested
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
end
