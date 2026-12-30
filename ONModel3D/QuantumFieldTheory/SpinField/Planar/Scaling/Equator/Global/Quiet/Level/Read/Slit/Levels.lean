module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Total
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! With uniformly many cells per level, the parity of a level
and the rank of the cell within that level determine its colour.
The moment scale is independent of the total number of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit

open Finset Real StatisticalMechanics
open Wall Prior.Sheet
open Plane (sample)

variable {m d k : ℕ} {J P T : Finset Site} {A D Q : ℝ}

structure Levels (m d k : ℕ) (P T : Finset Site) where
  layer : Fin k → Finset Site
  width : Fin k → ℕ
  inside : ∀ i, layer i ⊆ P
  cover : ∀ x ∈ P, ∃ i, x ∈ layer i
  disjoint : Pairwise fun i j => Disjoint (layer i) (layer j)
  ready : ∀ i, Grid.Ready m (width i) T (layer i)
  bound : ∀ i, (Grid.labels (width i) (layer i)).card ≤ d
  gap : ∀ i j, i.val + 2 ≤ j.val → ∀ x ∈ layer i, ∀ y ∈ layer j,
    33*(width i:ℝ) + 33*(width j:ℝ) < dist x y

namespace Levels

variable (l : Levels m d k P T)

abbrev Block (i : Fin k) := ↥(Grid.labels (l.width i) (l.layer i))
abbrev Index := Σ i, l.Block i

theorem count : Fintype.card l.Index ≤ k*d := by
  have h (i : Fin k) : Fintype.card (l.Block i) ≤ d := by
    unfold Block
    rw [Fintype.card_coe]
    exact l.bound i
  unfold Index
  rw [Fintype.card_sigma]
  exact (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul])

def tile (u : l.Index) : Tile m := (l.ready u.1).tiles u.2

theorem subset (u : l.Index) : (l.tile u).part ⊆ l.layer u.1 := filter_subset _ _

theorem pieces_eq : pieces l.tile univ = P := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact l.inside i.1 (l.subset i hi)
  intro hx
  obtain ⟨i,hi⟩ := l.cover x hx
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp (show x ∈ univ.biUnion
      (fun z : l.Block i => Grid.sites (l.width i) (l.layer i) z.val) by
    rwa [Grid.partition])
  exact mem_biUnion.mpr ⟨⟨i,u⟩,mem_univ _,hu⟩

theorem parts : Pairwise fun i j => Disjoint (l.tile i).part (l.tile j).part := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  by_cases he : i = j
  · subst j
    exact Grid.disjoint (u := a.val) (v := b.val)
      (fun e => h (congrArg (Sigma.mk i) (Subtype.ext e)))
  exact (l.disjoint he).mono (l.subset _) (l.subset _)

def rank (u : l.Index) := (Fintype.equivFin (l.Block u.1) u.2).val
def paint (u : l.Index) := 2*l.rank u + u.1.val%2

theorem paint_lt (u : l.Index) : l.paint u < 2*d := by
  have hh : l.rank u < Fintype.card (l.Block u.1) := (Fintype.equivFin _ u.2).isLt
  unfold Block at hh
  rw [Fintype.card_coe] at hh
  have := l.bound u.1
  rw [paint]
  omega

theorem apart {u v : l.Index} (h : u.1.val + 2 ≤ v.1.val) :
    Disjoint (l.tile u).big (l.tile v).big := by
  refine disjoint_left.mpr fun z hu hv => ?_
  obtain ⟨x,hx,hx'⟩ := (l.ready u.1).reach u.2.property hu
  obtain ⟨y,hy,hy'⟩ := (l.ready v.1).reach v.2.property hv
  rw [dist_comm] at hx'
  exact (l.gap _ _ h x hx y hy).not_ge ((dist_triangle x z y).trans (add_le_add hx' hy'))

theorem separate : Separated l.tile l.paint := by
  intro u v hne hp
  rw [paint,paint] at hp
  have he : u.1 ≠ v.1 := by
    rintro h
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    change i = j at h
    subst j
    have h₁ : l.rank ⟨i,a⟩ = l.rank ⟨i,b⟩ := by omega
    exact hne (congrArg (Sigma.mk i) ((Fintype.equivFin _).injective (Fin.ext h₁)))
  have h₁ : u.1.val ≠ v.1.val := fun e => he (Fin.ext e)
  rcases le_or_gt (u.1.val+2) v.1.val with h|h
  · exact l.apart h
  exact (l.apart (u := v) (v := u) (by omega)).symm

theorem colour (hj : Disjoint J P) : Colour J T l.tile l.paint (2*d) :=
  ⟨l.paint_lt,fun u => hj.mono_right ((l.subset u).trans (l.inside _)),
    fun u => (l.ready u.1).away u.2,l.parts,
    fun u v hu hp => (l.separate u v hu hp).mono (l.tile u).small_big (l.tile v).small_big⟩

include l in
theorem apply (h : Scale Q (2*d) A D) (hD : 0 < D) (hj : Disjoint J P)
    (hs : Sparse (J ∪ P) Q) (hJ : J ⊆ box m) (hT : T ⊆ box m) :
    Moment (sample m).toMeasure (gain m J P T) A (exp (D*(1+(k:ℝ)*d))) := by
  have he := h (l.colour hj) l.separate (by rwa [l.pieces_eq]) hJ hT
  have hs' : gain m J T P = gain m J P T := by
    funext x
    rw [gain,gain,union_right_comm J T P]
    ring
  rw [l.pieces_eq,hs'] at he
  exact he.enlarge (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (by exact_mod_cast l.count)) hD.le))

end Levels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit
end
