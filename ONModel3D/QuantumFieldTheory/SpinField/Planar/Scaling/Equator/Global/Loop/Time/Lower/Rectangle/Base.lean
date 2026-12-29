module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Space

/-! A planar buffered record agrees with the full planar record within
each doubled screening box. The far reading may occupy any finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle

open Finset StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Prior.Square (below below_place)
open Plane (place)
open Recovery.Relay.Screen (Rectangular)
open Recovery.Block.Screen (region Separates)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

theorem rectangular_of_agree {T V Z Z₀ : Finset Site} {r : ℕ}
    (hT : region T (2*r) ⊆ V) (hZ : Z ∩ V = Z₀ ∩ V)
    (h : Rectangular T r Z₀) : Rectangular T r Z := by
  intro c hc U hU
  obtain ⟨K,hK,h₀⟩ := h c hc U hU
  have hb : Z ∩ move c (box (2*r)) = Z₀ ∩ move c (box (2*r)) := by
    ext x
    simp only [mem_inter]
    by_cases hx : x ∈ move c (box (2*r))
    · have hV := hT (mem_biUnion.mpr ⟨c,hc,hx⟩)
      have hz := Finset.ext_iff.mp hZ x
      simp only [mem_inter,hV,and_true] at hz
      simpa only [hx,and_true] using hz
    · simp only [hx,and_false]
  exact ⟨K,hK,by rwa [union_inter_distrib_right,hb,← union_inter_distrib_right]⟩

theorem plane_base (e : Site × Site) {A B C : Finset Sweep.Site} {V : Finset Site}
    (hV : V.image below ⊆ C) (hC : C.image place ⊆ rect e)
    (hplane : ∀ x ∈ rect e, place (below x) = x) (hCB : Disjoint C B) :
    Disjoint V (B.image place) ∧
      (C.image place \ A.image place) ∩ V = (rect e \ (A.image place ∪ B.image place)) ∩ V := by
  have hB : Disjoint V (B.image place) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx'
    have hc := hV (mem_image_of_mem below hx)
    rw [below_place] at hc
    exact Finset.disjoint_left.mp hCB hc hz
  refine ⟨hB,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hx,hVx⟩ := mem_inter.mp hx
    obtain ⟨hx,hxA⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hC hx,fun hu =>
      (mem_union.mp hu).elim hxA (Finset.disjoint_left.mp hB hVx)⟩,hVx⟩
  · intro hx
    obtain ⟨hx,hVx⟩ := mem_inter.mp hx
    obtain ⟨hx,hxAB⟩ := mem_sdiff.mp hx
    have hC' : x ∈ C.image place :=
      mem_image.mpr ⟨below x,hV (mem_image_of_mem below hVx),hplane x hx⟩
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hC',fun h => hxAB (mem_union_left _ h)⟩,hVx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Rectangle
end
