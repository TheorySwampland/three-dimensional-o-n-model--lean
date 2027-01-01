module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Distant

/-! Lift every site of the retained components to its parent.
A registration apart from these parents comes from the full
unrestricted fiber of the first contact graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical
variable {I J X Y : Type} {S : Finset I} {F : Gas I} {H : Gas X}
    {Q : Gas Y} {T : Finset (Finset X)} {U : I → Finset Y} {P : Finset Y}
    {r : Registration (blocks F) (pieces F S) H T J} {up : Y → X}
    {V : Finset I} {d : I → ℕ} {l : J → ℕ} {n : ℕ}

def parentsAt (up : Y → X) (P : Finset Y) (U : I → Finset Y) (V : Finset I) :=
  (P ∪ V.biUnion U).image up

theorem count (hp : P.card ≤ n) (hv : V ⊆ S)
    (hd : ∀ i ∈ S, (U i).card ≤ d i) :
    (parentsAt up P U V).card ≤ n + ∑ i ∈ V, d i :=
  card_image_le.trans ((card_union_le ..).trans (add_le_add hp
    (card_biUnion_le.trans (sum_le_sum fun i hi => hd i (hv hi)))))

structure Parents (r : Registration (blocks F) (pieces F S) H T J)
    (up : Y → X) (Q : Gas Y) (U : I → Finset Y) : Prop where
  nonempty : ∀ i ∈ S, (U i).Nonempty
  contact : ∀ x y, Q.clash x y → H.clash (up x) (up y)
  touches : ∀ j ∈ r.domain, ∀ i ∈ r.label j, ∀ y ∈ U i,
    ∀ x, Q.clash x y → ∃ z ∈ r.site j, H.clash (up x) z

theorem Parents.of_contains (hn : ∀ i ∈ S, (U i).Nonempty)
    (hc : ∀ x y, Q.clash x y → H.clash (up x) (up y))
    (ht : ∀ j ∈ r.domain, ∀ i ∈ r.label j, ∀ y ∈ U i, up y ∈ r.site j) :
    Parents r up Q U :=
  ⟨hn,hc,fun j hj i hi y hy x h => ⟨up y,ht j hj i hi y hy,hc x y h⟩⟩

theorem Parents.live (h : Parents r up Q U) (j : J) (hj : j ∈ r.domain)
    (ha : H.Apart (parentsAt up P U V) (r.site j)) :
    r.label j ∈ pieces F (free (adjacent Q S U) (close Q S U P) S V) := by
  have hh := mem_filter.mp (r.inside j hj)
  have he (i : I) (hi : i ∈ r.label j) : Q.Apart (P ∪ V.biUnion U) (U i) :=
    fun x hx y hy hc => by
      obtain ⟨z,hz,he⟩ := h.touches j hj i hi y hy x hc
      exact ha _ (mem_image_of_mem up hx) z hz he
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hh.2⟩
  intro i hi
  refine mem_filter.mpr ⟨mem_powerset.mp hh.1 hi,?_,?_,?_⟩
  · exact fun hx => (mem_filter.mp hx).2 fun x hm => he i hi x (mem_union_left _ hm)
  · intro hx
    obtain ⟨y,hy⟩ := h.nonempty i (mem_powerset.mp hh.1 hi)
    exact he i hi y (mem_union_right _ (mem_biUnion.mpr ⟨i,hx,hy⟩)) y hy (Q.self y)
  intro k hk hx
  exact (mem_filter.mp hx).2 fun x hm => he i hi x (mem_union_right _
    (mem_biUnion.mpr ⟨k,hk,hm⟩))

theorem Parents.count (hp : P.card ≤ n) (hv : V ⊆ S)
    (hd : ∀ i ∈ S, (U i).card ≤ d i) (hl : ∀ j ∈ r.domain, (r.site j).card ≤ l j)
    {D : Finset (Finset I)} {W : Finset J}
    (hw : W ⊆ Translation.Vacuum.over r.domain r.label D) :
    (parentsAt up P U V ∪ W.biUnion r.site).card ≤
      (n + ∑ i ∈ V, d i) + ∑ i ∈ W, l i :=
  (card_union_le ..).trans (add_le_add (Cap.count hp hv hd)
    (card_biUnion_le.trans (sum_le_sum fun j hj => hl j (mem_over.mp (hw hj)).1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
