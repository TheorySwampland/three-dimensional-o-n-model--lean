module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Domain
import Mathlib.Tactic.Tauto

/-! Restrict the primitive to the belt without altering any
measured increment there. On the restricted primitive the
two-strip expression is the ordinary grid edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Finset
open Refined.Valuation (Cut Grid four edge edge_eq)
open Refined.Parity (Represents)
open Refined.Refinement (Ignores restrict ignores_restrict)

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S U A B X I E O : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Finset ι → VonNeumannAlgebra H} {x Ω : H} {wide : ι → ι → Prop}
    {p : Grid ι} {f : Finset ι → ℝ}

namespace Restricted

theorem trim (t : Restricted M x Ω wide S f) : Restricted M x Ω wide S (restrict S f) := by
  refine ⟨t.base,t.unit,fun {U A B} c => ⟨?_,(t.reads c).2⟩⟩
  have h₁ := (union_subset_iff.mp c.valid).1
  have h₂ := (union_subset_iff.mp h₁).1
  have h₃ := union_subset h₂ (union_subset_iff.mp c.valid).2
  rw [Represents]
  have he : four (restrict S f) U A B = four f U A B := by
    simp only [four,Refinement.restrict,inter_eq_left.mpr h₁,inter_eq_left.mpr h₂,inter_eq_left.mpr h₃,
      inter_eq_left.mpr c.valid]
  rw [he]
  exact (t.reads c).1

theorem edge_eq_of (h : Ignores (O \ I) f) (p : Grid ι) (hl : I ⊆ E) (hu : E ⊆ O) :
    edge (p.energy f) E = four (p.energy f) ∅ (E \ I) (O \ E) := by
  have hx : E ∩ (O \ I) = E \ I := by
    ext i
    have he : i ∈ E → i ∈ O := fun hi => hu hi
    simp only [mem_inter,mem_sdiff]
    tauto
  have hy : Eᶜ ∩ (O \ I) = O \ E := by
    ext i
    have he : i ∈ I → i ∈ E := fun hi => hl hi
    simp only [mem_inter,mem_sdiff,mem_compl]
    tauto
  have he : (E \ I) ∪ (O \ E) = O \ I := by
    rw [← hx,← hy,← union_inter_distrib_right,union_compl,univ_inter]
  rw [edge_eq,← h.energy p E,← h.energy p Eᶜ,← h.energy p univ,hx,hy,univ_inter]
  simp only [four,empty_union,he]

theorem edge_trim (t : Restricted M x Ω wide (O \ I) f)
    (hp : ∀ i j, p.separated i j → wide i j) (hl : I ⊆ E) (hu : E ⊆ O) :
    edge (p.energy (restrict (O \ I) f)) E = four (p.energy f) ∅ (E \ I) (O \ E) := by
  rw [edge_eq_of (ignores_restrict (O \ I) f) p hl hu]
  have hx : E \ I ⊆ O \ I := sdiff_subset_sdiff hu Subset.rfl
  have hy : O \ E ⊆ O \ I := sdiff_subset_sdiff Subset.rfl hl
  simp only [four,empty_union,t.trim.agree t hp hx,t.trim.agree t hp hy,
    t.trim.agree t hp (empty_subset _),t.trim.agree t hp (union_subset hx hy)]

theorem restored (t : Restricted M x Ω wide S f) (hm : Ignores X M) (hf : Ignores X f)
    (c : Cut wide (fun T => T ∩ X ⊆ S) U A B) : Represents M x Ω f U A B := by
  have hc : Cut wide (· ⊆ S) (U ∩ X) (A ∩ X) (B ∩ X) := by
    refine ⟨?_,c.left.mono inter_subset_left inter_subset_left,
      c.right.mono inter_subset_left inter_subset_left,fun _ i _ j =>
        c.apart _ (mem_inter.mp i).1 _ (mem_inter.mp j).1⟩
    rw [← union_inter_distrib_right,← union_inter_distrib_right]
    exact c.valid
  have he := (t.reads hc).1
  rw [Represents,Parity.changeAt,hm.observed,hm.observed] at he
  have hg (Z : Finset ι) := hf Z
  have hh (Z : Finset ι) := hm.cost x Ω Z
  simp only [four,← union_inter_distrib_right,hg,hh] at he
  exact he

end Restricted
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
