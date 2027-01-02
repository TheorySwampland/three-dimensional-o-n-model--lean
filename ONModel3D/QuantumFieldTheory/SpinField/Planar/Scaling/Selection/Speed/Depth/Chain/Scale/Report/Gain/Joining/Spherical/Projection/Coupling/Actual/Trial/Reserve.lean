module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Priority

/-! Retain the original division off the protected sets. On a hit return
a winning protected set as well as its receiving cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

open Finset

variable {I A : Type} [LinearOrder I] {s : I → Set Atlas.Space}
    {d : A → Set Atlas.Space} {r : A → ℝ} {c : A → I}
    {x : Atlas.Space} {i j : I} {a b : A}

def reserve (s : I → Set Atlas.Space) (d : A → Set Atlas.Space)
    (r : A → ℝ) (c : A → I) (i : I) : Set Atlas.Space :=
  (s i \ ⋃ a, d a) ∪ ⋃ a, if c a = i then {x | Winner d r c a x} else ∅

theorem mem_reserve : x ∈ reserve s d r c i ↔
    (x ∈ s i ∧ ∀ a, x ∉ d a) ∨ ∃ a, c a = i ∧ Winner d r c a x := by
  simp only [reserve,Set.mem_union,Set.mem_sdiff,Set.mem_iUnion,not_exists]
  refine or_congr Iff.rfl (exists_congr fun a => ?_)
  by_cases h : c a = i <;> simp [h]

theorem reserve_fallback (h : ∀ a, x ∉ d a) :
    x ∈ reserve s d r c i ↔ x ∈ s i := by
  rw [mem_reserve]
  exact ⟨fun h' => h'.elim And.left fun ⟨a,_,ha⟩ => (h a ha.1).elim,fun hi => .inl ⟨hi,h⟩⟩

theorem reserve_witness (hx : x ∈ reserve s d r c i) (he : ∃ a, x ∈ d a) :
    ∃ a, c a = i ∧ Winner d r c a x := by
  rcases mem_reserve.mp hx with h|h
  · obtain ⟨a,ha⟩ := he
    exact (h.2 a ha).elim
  exact h

theorem reserve_winner (s : I → Set Atlas.Space) (ha : Winner d r c a x) :
    x ∈ reserve s d r c (c a) := mem_reserve.mpr (.inr ⟨a,rfl,ha⟩)

theorem Division.reserve [Fintype A] (hs : Division s) (hd : ∀ a, MeasurableSet (d a))
    (r : A → ℝ) (c : A → I) : Division (Aperture.reserve s d r c) where
  measurable i := by
    refine ((hs.measurable i).diff (.iUnion hd)).union (.iUnion fun a => ?_)
    split
    · exact winner_measurable hd r c a
    exact MeasurableSet.empty
  disjoint i j hij := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    by_cases he : ∃ a, x ∈ d a
    · obtain ⟨a,ha,h₁⟩ := reserve_witness hx he
      obtain ⟨b,hb,h₂⟩ := reserve_witness hy he
      exact hij (ha.symm.trans ((h₁.agree h₂).trans hb))
    have hm := not_exists.mp he
    exact Set.disjoint_left.mp (hs.disjoint hij)
      ((reserve_fallback hm).mp hx) ((reserve_fallback hm).mp hy)
  cover x hx := by
    by_cases he : ∃ a, x ∈ d a
    · obtain ⟨a,ha⟩ := winner r c he
      exact ⟨c a,reserve_winner _ ha⟩
    obtain ⟨i,hi⟩ := hs.cover x hx
    exact ⟨i,(reserve_fallback (not_exists.mp he)).mpr hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
