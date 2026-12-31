module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Finiteness

/-! On the tested finite partition both the actual vector and
the vacuum pay for their smaller ordinary gaps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt

open Finset
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Valuation (observed Grid)
open Refined.Parity (outside Within Tested Far)
open Refined.Form (Triple)
open scoped ENNReal

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {I S O : Finset ι}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : Finset ι → VonNeumannAlgebra H} {x Ω : H}
    {wide : ι → ι → Prop} {p : Grid ι} {f : Finset ι → ℝ}

namespace Nested

local notation "X" => S \ I
local notation "Y" => O \ S
local notation "V" => Oᶜ

variable (h : Nested M I S O)
include h

private theorem paid_one (m : Parity.Bounded M Ω) (hx : ‖x‖ = 1)
    (hf : FiniteInfo x (outside M) (M S))
    (hu' : observed M x X I Sᶜ ≠ ⊤) (hv' : observed M x Y V X ≠ ⊤) :
    Paid x (M I) (M S) (M O) := by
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
  have ho := h.opposite m
  rw [m.measured] at hu' hv'
  have ht := finite_chain m.vacuum hx (m.test I) (m.test V)
    (m.triple hv hi.symm hu.symm) hc' ha' hb' (m.triple hw hr hu.symm)
    (m.apart _) ho.1 ho.2 (by rw [← m.union,b]; exact hf)
    (by rw [← m.union,c]; exact hu') hv'
  rw [← m.union,c,← m.union,b,h₁,h₂] at ht
  exact ⟨ht.1,ht.2⟩

theorem paid (t : Tested M x Ω wide f) (hi : Far wide p I Sᶜ) (ho : Far wide p V X)
    (hf : Within M x Ω S) :
    Paid x (M I) (M S) (M O) ∧ Paid Ω (M I) (M S) (M O) := by
  have h₁ := (t.reads (U := X) (A := I) (B := Sᶜ) ⟨trivial,
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 hj),
    (disjoint_compl_right (a := S)).mono_left sdiff_subset,
    fun i h j k => (hi i h j k).1⟩).2
  have h₂ := (t.reads (U := Y) (A := V) (B := X) ⟨trivial,
    (disjoint_compl_right (a := O)).mono_left sdiff_subset,
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1),
    fun i h j k => (ho i h j k).1⟩).2
  exact ⟨h.paid_one t.base t.unit hf.1 h₁.1 h₂.1,
    h.paid_one t.base t.base.vacuum.unit hf.2 h₁.2 h₂.2⟩

end Nested
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Belt
