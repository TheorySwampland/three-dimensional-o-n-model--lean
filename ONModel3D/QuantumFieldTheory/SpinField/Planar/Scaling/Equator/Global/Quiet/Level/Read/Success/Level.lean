module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Five coverings suffice. A single scale works for the flat
digits and both upper shells since each pre-read table stays on
at most two graphs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Finset Real StatisticalMechanics
open Slit (Levels Moment Scale)
open Equator.Prior (Cut flat)
open Equator.Prior.Sheet (Covered gain)
open Equator.Prior.Volume
open Equator.Plane (layer sample)
open UniqueCFT.Entropy

variable {n l d : ℕ} {Z P Q R : Finset Sweep.Site} {T : Finset Site} {A D : ℝ}

def density : ℝ := 40000 * (|(1:ℝ)|+1) * (2:ℕ)

private theorem flat_box (h : Z ⊆ layer n) : flat Z ⊆ box n :=
  (Finset.image_subset_image h).trans
    (show flat (layer n) ⊆ box n from fun _ hx => (mem_layer.mp hx).1)

private theorem planes (h : Scale density (2*d) A D) (hD : 0 < D)
    (he : Levels n d l (flat P) (flat R))
    (hz : Z ⊆ layer n) (hr : R ⊆ layer n) (hp : Disjoint Z P)
    (hc : Covered 2 1 (flat Z ∪ flat P)) :
    Moment (sample n).toMeasure (gain n (flat Z) (flat P) (flat R)) A
      (exp (D*(1+(l:ℝ)*d))) :=
  he.apply h hD (flat_disjoint hp) (Wall.Sparse.graph hc) (flat_box hz) (flat_box hr)

structure Shell (n d l : ℕ) (P R : Finset Sweep.Site) (T : Finset Site) where
  plane : Levels n d l (flat P) (flat R)
  shell : Levels n d l T (flat P ∪ flat R)
  sheets : Covered 2 1 (flat (layer n) ∪ T)

theorem Shell.cost (r : Shell n d l P R T) (c : Cut n Z P R T)
    (h : Scale density (2*d) A D) (hD : 0 < D) :
    PairCost n Z P R T A (D*(1+(l:ℝ)*d)) := by
  have hz : Z ⊆ layer n := by rw [← c.cover]; exact Subset.trans subset_union_left subset_union_left
  have hp : P ⊆ layer n := by rw [← c.cover]; exact Subset.trans subset_union_right subset_union_left
  have hr : R ⊆ layer n := by rw [← c.cover]; exact subset_union_right
  have hu : flat Z ⊆ flat (layer n) := Finset.image_subset_image hz
  have hv : flat P ⊆ flat (layer n) := Finset.image_subset_image hp
  have h₁ := r.sheets.mono ((union_subset hu hv).trans subset_union_left)
  have h₂ := r.sheets.mono (union_subset_union hu (Subset.refl T))
  exact ⟨planes h hD r.plane hz hr c.left h₁,
    r.shell.apply h hD (record_apart c).1 (Wall.Sparse.graph h₂)
      (flat_box hz) (union_subset (flat_box hp) (flat_box hr))⟩

namespace Gate

variable {g : Gate n Z P Q}

structure Plan (g : Gate n Z P Q) (d l : ℕ) where
  table : Levels n d l (flat g.C) (flat g.D)
  inner : Shell n d l P g.E g.T
  outer : Shell n d l g.W g.F g.U

theorem Plan.cost (r : g.Plan d l) (h : Scale density (2*d) A D) (hD : 0 < D) :
    g.Cost A (D*(1+(l:ℝ)*d)) := by
  have hu : flat Z ⊆ flat (layer n) := Finset.image_subset_image g.base
  have hv : flat g.C ⊆ flat (layer n) := Finset.image_subset_image g.collar
  exact ⟨planes h hD r.table g.base g.strip g.left
      (r.inner.sheets.mono ((union_subset hu hv).trans subset_union_left)),
    r.inner.cost g.inner h hD,r.outer.cost g.outer h hD⟩

theorem uniform (d : ℕ) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ {m j : ℕ} {J S L : Finset Sweep.Site} {g : Gate m J S L},
      g.Plan d j → g.Cost A (D*(1+(j:ℝ)*d)) := by
  obtain ⟨a,b,ha,hb,h⟩ := Slit.scale (Q := density) (by unfold density; positivity) (2*d)
  exact ⟨a,b,ha,hb,fun r => r.cost h hb⟩

end Gate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
