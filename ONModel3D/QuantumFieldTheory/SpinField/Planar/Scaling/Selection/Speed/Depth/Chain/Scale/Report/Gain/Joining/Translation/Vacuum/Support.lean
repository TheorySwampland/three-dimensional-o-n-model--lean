module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Fold

/-! The exclusion rule for a group of atoms depends only on its occupied parent cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I X : Type*} {H : Gas X} {U : I → Finset X}
    {s t : Finset I}

def touch (H : Gas X) (U : I → Finset X) : Gas I where
  clash i j := i = j ∨ ¬H.Apart (U i) (U j)
  self _ := .inl rfl
  symm := fun {_ _} h => h.imp Eq.symm fun hn he => hn he.flip

theorem apart_touch (h : (touch H U).Apart s t) : H.Apart (s.biUnion U) (t.biUnion U) := by
  intro x hx y hy he
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  exact h i hi j hj (.inr fun hh => hh x hx y hy he)

theorem touch_apart (h : H.Apart (s.biUnion U) (t.biUnion U))
    (hs : ∀ i ∈ s, (U i).Nonempty) : (touch H U).Apart s t := by
  intro i hi j hj he
  have ha : H.Apart (U i) (U j) :=
    h.restrict (subset_biUnion_of_mem U hi) (subset_biUnion_of_mem U hj)
  rcases he with rfl|hn
  · obtain ⟨x,hx⟩ := hs i hi
    exact ha x hx x hx (H.self x)
  exact hn ha

theorem project_support (H : Gas X) (U : I → Finset X) (S : Finset I)
    (hs : ∀ i ∈ S, (U i).Nonempty) :
    Projects (blocks (touch H U)) (blocks H) (pieces (touch H U) S)
      (fun t => t.biUnion U) := by
  intro s h₁ t _
  have hu : ∀ i ∈ s, (U i).Nonempty :=
    fun i hi => hs _ (mem_powerset.mp (mem_filter.mp h₁).1 hi)
  constructor
  · rintro (rfl|hn)
    · exact .inl rfl
    exact .inr fun ha => hn (touch_apart ha hu)
  intro he
  refine .inr fun ha => ?_
  have hb := apart_touch ha
  rcases he with he|hn
  · change s.biUnion U = t.biUnion U at he
    obtain ⟨i,hi⟩ := (mem_filter.mp h₁).2.1
    obtain ⟨x,hx⟩ := hu i hi
    have hv : x ∈ s.biUnion U := mem_biUnion.mpr ⟨i,hi,hx⟩
    exact hb x hv x (he ▸ hv) (H.self x)
  exact hn hb

def region (U : I → Finset X) : Atom I → Finset X
  | .inl i => U i
  | .inr t => t.biUnion U

theorem region_nonempty {G : Gas I} (hs : ∀ i ∈ s, (U i).Nonempty) :
    ∀ i ∈ atoms G s, (region U i).Nonempty := by
  rintro (i|t) hi
  · exact hs i (inl_mem_disjSum.mp hi)
  obtain ⟨ht,hc⟩ := mem_filter.mp (inr_mem_disjSum.mp hi)
  obtain ⟨i,hj⟩ := hc.1
  obtain ⟨x,hx⟩ := hs i (mem_powerset.mp ht hj)
  exact ⟨x,mem_biUnion.mpr ⟨i,hj,hx⟩⟩

theorem tracks {G : Gas I} (h : ∀ i j, G.clash i j → ¬ H.Apart (U i) (U j)) :
    Tracks G (touch H (region U)) where
  pair he := .inr (h _ _ he)
  mark hi he := .inr fun ha =>
    h _ _ he (ha.restrict (subset_biUnion_of_mem U hi) Subset.rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
