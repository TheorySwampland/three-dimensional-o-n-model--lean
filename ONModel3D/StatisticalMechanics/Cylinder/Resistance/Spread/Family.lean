module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Path
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Sparse
import Mathlib.Tactic

/-! Extract a family of starting vertices with distinct coordinates.
The list of possible families depends only on the fixed local box. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread

open Finset Typical Resistance.Geometry

variable {s H k : ℕ} {x v : Site} {b : Fin 3} {X : Finset Site}

structure Family (H k : ℕ) (b : Fin 3) (X : Finset Site) : Prop where
  inside : X ⊆ box (5*H)
  count : X.card = k
  distinct : Set.InjOn (fun x : Site => x b) (X : Set Site)

private theorem project (hk : k^3 < X.card) :
    ∃ b : Fin 3, k ≤ (X.image (fun x => x b)).card := by
  by_contra! h
  let Y (j : Fin 3) := X.image (fun x => x j)
  have hs : X ⊆ Fintype.piFinset Y := by
    intro x hx
    exact Fintype.mem_piFinset.mpr fun _ => mem_image_of_mem _ hx
  have hc := card_le_card hs
  rw [Fintype.card_piFinset] at hc
  have hp : (∏ j, (Y j).card) ≤ ∏ _j : Fin 3, k :=
    prod_le_prod (fun j _ => (h j).le)
  exact hk.not_ge (hc.trans (by simpa using hp))

theorem select {x : Site → ℝ} {a : ℝ} (hk : k^3 < H) (h : ¬ Sparse H x a) :
    ∃ b X, Family H k b X ∧ ∀ u ∈ X, x u < a := by
  let B := (box (5*H)).filter fun u => x u < a
  have hs : H ≤ B.card := not_lt.mp h
  obtain ⟨b,hb⟩ := project (hk.trans_le hs)
  obtain ⟨Y,hY,hc⟩ := exists_subset_card_eq hb
  have hy : Set.SurjOn (fun x : Site => x b) (B : Set Site) (Y : Set ℤ) :=
    fun _ hu => mem_image.mp (hY hu)
  obtain ⟨X,hX,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hy
  rw [← he,card_image_of_injOn hi] at hc
  exact ⟨b,X,⟨hX.trans (filter_subset ..),hc,hi⟩,fun u hu => (mem_filter.mp (hX hu)).2⟩

noncomputable def families (H k : ℕ) : Finset (Fin 3 × Finset Site) := by
  classical
  exact (univ ×ˢ (box (5*H)).powerset).filter fun q => Family H k q.1 q.2

theorem mem_families {q : Fin 3 × Finset Site} :
    q ∈ families H k ↔ Family H k q.1 q.2 := by
  classical
  rw [families,mem_filter]
  exact and_iff_right_of_imp fun h => mem_product.mpr ⟨mem_univ _,mem_powerset.mpr h.inside⟩

theorem near (hs : 20*H ≤ s) (hx : x ∈ box (5*H)) (b : Fin 3) (hv : v ∈ cube s) :
    path b x (dest H b x v) ⊆ box (7*s) := by
  have hm : Monotone box := monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ
  exact (path_box b hx (dest_mem b hs hx hv)).trans (hm (by omega))

variable {I : Type} [DecidableEq I] {p : Site → I}

def horizontal (p : Site → I) (H : ℕ) (b : Fin 3) (v x : Site) :=
  (line b x (dest H b x v)).image p

def vertical (p : Site → I) (H : ℕ) (b : Fin 3) (v x : Site) :=
  (plane b x (dest H b x v)).image p

theorem Family.lines (hf : Family H k b X) (hs : 20*H ≤ s) (hv : v ∈ cube s)
    (hp : Set.InjOn p (box (7*s) : Set Site)) :
    Set.PairwiseDisjoint (X : Set Site) (horizontal p H b v) := by
  intro x hx y hy hn
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,he⟩ := mem_image.mp hz'
  have hwu : w = u := hp (near hs (hf.inside hy) b hv (mem_union_left _ hw))
    (near hs (hf.inside hx) b hv (mem_union_left _ hu)) he
  subst w
  exact hn (hf.distinct hx hy ((line_coord hu).symm.trans (line_coord hw)))

theorem Family.planes (hf : Family H k b X) (hs : 20*H ≤ s) (hv : v ∈ cube s)
    (hp : Set.InjOn p (box (7*s) : Set Site)) :
    Set.PairwiseDisjoint (X : Set Site) (vertical p H b v) := by
  intro x hx y hy hn
  refine disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw,he⟩ := mem_image.mp hz'
  have hwu : w = u := hp (near hs (hf.inside hy) b hv (mem_union_right _ hw))
    (near hs (hf.inside hx) b hv (mem_union_right _ hu)) he
  subst w
  exact hn (hf.distinct hx hy (add_left_cancel ((plane_coord hu).symm.trans (plane_coord hw))))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread
