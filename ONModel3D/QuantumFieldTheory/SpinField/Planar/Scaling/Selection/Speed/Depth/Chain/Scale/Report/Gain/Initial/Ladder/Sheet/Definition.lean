module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Layer.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Side
import Mathlib.Tactic.Linarith

/-! Two tables described tile by tile. All rooms and all cells of the
first table lie in the rooms of one common coarse subdivision, which
decides the side of the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory Finset StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter.Window (Near)
open Recovery.Letter.Piece (Index room rooms rooms_disjoint)
open Block (width)
open scoped Classical

variable {H I₁ I₂ : Type}

structure Sheet (q : ℕ) (d K m : ℝ) (c : Site) (L : ℕ) (v : Site)
    (R : Near → H → Finset Site) (β : Near → H → Index q)
    (D₁ : Near → I₁ → Finset Site) (γ : Near → I₁ → Index q) (a : Near → I₁ → ℝ)
    (D₂ : Near → I₂ → Finset Site) (h : Near → I₂ → H) (κ : Near → I₂ → ℝ) : Prop where
  room : ∀ b k, R b k ⊆ room c L (v+b.val) (β b k)
  apart : ∀ b, Pairwise fun i j => Disjoint (R b i) (R b j)
  full : ∀ b, ∀ x ∈ Block.tile c L (v+b.val), ∃ k, x ∈ R b k
  first_room : ∀ b i, D₁ b i ⊆ Recovery.Letter.Piece.room c L (v+b.val) (γ b i)
  first_apart : ∀ b, Pairwise fun i j => Disjoint (D₁ b i) (D₁ b j)
  second_room : ∀ b j, D₂ b j ⊆ R b (h b j)
  second_apart : ∀ b, Pairwise fun i j => Disjoint (D₂ b i) (D₂ b j)
  second_full : ∀ b k, ∀ x ∈ R b k, ∃ j, x ∈ D₂ b j
  first_small : ∀ b i, ∀ x ∈ D₁ b i, ∀ z ∈ D₁ b i, ‖x-z‖ ≤ d * width L
  second_small : ∀ b j, ∀ x ∈ D₂ b j, ∀ z ∈ D₂ b j, ‖x-z‖ ≤ d * width L
  positive : ∀ b i, 0 < a b i
  bound : ∀ b i, a b i ≤ K*m
  factor : ∀ b j, κ b j ∈ Set.Icc 1 K

variable {q n : ℕ} {d K m : ℝ} {c v : Site} {L : ℕ}
    {R : Near → H → Finset Site} {β : Near → H → Index q}
    {D₁ : Near → I₁ → Finset Site} {γ : Near → I₁ → Index q} {a : Near → I₁ → ℝ}
    {D₂ : Near → I₂ → Finset Site} {h : Near → I₂ → H} {κ : Near → I₂ → ℝ}

theorem room_unique {b b' : Near} {k k' : Index q} {x : Site}
    (hx : x ∈ room c L (v+b.val) k) (hx' : x ∈ room c L (v+b'.val) k') : (b,k) = (b',k') :=
  by_contra fun hn => disjoint_left.mp (rooms_disjoint c L v q hn) hx hx'

theorem room_tile {b : Near} {k : Index q} : room c L (v+b.val) k ⊆ Block.tile c L (v+b.val) :=
  filter_subset _ _

private theorem apart_of {J : Type} {D : Near → J → Finset Site} {g : Near → J → Index q}
    (hD : ∀ b, Pairwise fun i j => Disjoint (D b i) (D b j))
    (hr : ∀ b i, D b i ⊆ room c L (v+b.val) (g b i)) :
    Pairwise fun i j : Near × J => Disjoint (D i.1 i.2) (D j.1 j.2) := by
  rintro ⟨b,i⟩ ⟨b',j⟩ hn
  refine disjoint_left.mpr fun x hx hx' => ?_
  have hb := congrArg Prod.fst (room_unique (hr b i hx) (hr b' j hx'))
  subst hb
  exact disjoint_left.mp (hD b fun he => hn (congrArg (Prod.mk b) he)) hx hx'

private theorem child_mem {j : Near × Index q} {x : Site} (hx : x ∈ rooms c L v q j) :
    x ∈ Recovery.Letter.Piece.cells c L v q 1 (j.1,j.2,fun _ => 0) := by
  obtain ⟨⟨b,i,l⟩,rfl,hx'⟩ := Recovery.Letter.Piece.child (r := 1) one_pos hx
  have hl : l = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  rwa [hl] at hx'

variable (S : Sheet q d K m c L v R β D₁ γ a D₂ h κ)

include S

theorem Sheet.height [Fintype H] (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10)
    (hb : (q : ℝ)⁻¹ ≤ Block.Band.margin n / 3) :
    Recovery.Letter.Height.Test n c L v (fun k : Near × H => R k.1 k.2)
      (fun k => Recovery.Letter.Piece.tag c L v q (k.1,β k.1 k.2)) := by
  have hT := Recovery.Letter.Piece.height c L v hq hs hb
  have hin (k : Near × H) : R k.1 k.2 ⊆ rooms c L v q (k.1,β k.1 k.2) := S.room k.1 k.2
  refine ⟨apart_of (D := R) (g := β) S.apart S.room,?_,?_,?_⟩
  · refine Subset.antisymm (biUnion_subset.mpr fun k _ => (hin k).trans
      Recovery.Letter.Piece.room_inside) ?_
    intro x hx
    rw [← hT.cover] at hx
    obtain ⟨⟨b,k⟩,_,hk⟩ := mem_biUnion.mp hx
    obtain ⟨j,hj⟩ := S.full b x (room_tile hk)
    exact mem_biUnion.mpr ⟨(b,j),mem_univ _,hj⟩
  · exact fun k x hx z hz => hT.small _ x (hin k hx) z (hin k hz)
  · exact fun b k x hk i hx => hT.side b k x hk _ (hin i hx)

theorem Sheet.double [Fintype H] (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10)
    (hb : (q : ℝ)⁻¹ ≤ Block.Band.margin n / 3) :
    Double n d K m c L v (fun k : Near × H => R k.1 k.2)
      (fun k => Recovery.Letter.Piece.tag c L v q (k.1,β k.1 k.2))
      (fun i : Near × I₁ => D₁ i.1 i.2)
      (fun i => Recovery.Letter.Piece.tag c L v q (i.1,γ i.1 i.2))
      (fun j : Near × I₂ => D₂ j.1 j.2) (fun j => (j.1,h j.1 j.2))
      (fun i => a i.1 i.2) (fun j => κ j.1 j.2) where
  heights := S.height hq hs hb
  inner k hk _ hx := Recovery.Letter.Piece.inner (r := 1) (j := (k.1,β k.1 k.2,fun _ => 0))
    hq hs hk (child_mem (j := (k.1,β k.1 k.2)) (S.room k.1 k.2 hx))
  outer k hk _ hx := Recovery.Letter.Piece.outer (r := 1) (j := (k.1,β k.1 k.2,fun _ => 0))
    hk (child_mem (j := (k.1,β k.1 k.2)) (S.room k.1 k.2 hx))
  first := apart_of (D := D₁) (g := γ) S.first_apart S.first_room
  second := apart_of (D := D₂) (g := fun b j => β b (h b j)) S.second_apart
    fun b j => (S.second_room b j).trans (S.room b _)
  ball i _ hx := Recovery.Letter.Piece.room_inside (j := (i.1,γ i.1 i.2)) (S.first_room i.1 i.2 hx)
  tags i _ hx k hk := congrArg (Recovery.Letter.Piece.tag c L v q)
    (room_unique (S.room k.1 k.2 hk) (S.first_room i.1 i.2 hx))
  inside j := S.second_room j.1 j.2
  cover k x hx := by
    obtain ⟨j,hj⟩ := S.second_full k.1 k.2 x hx
    exact ⟨(k.1,j),hj⟩
  small₁ i := S.first_small i.1 i.2
  small₂ j := S.second_small j.1 j.2
  positive i := S.positive i.1 i.2
  bound i := S.bound i.1 i.2
  factor j := S.factor j.1 j.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
