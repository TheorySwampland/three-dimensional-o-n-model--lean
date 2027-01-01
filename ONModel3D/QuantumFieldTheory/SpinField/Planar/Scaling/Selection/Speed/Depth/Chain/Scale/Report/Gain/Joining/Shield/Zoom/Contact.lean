module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Mark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer each contact to a physical occupied position at its own
level. The whole row may be empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter (Placement Register Mesh Cubes)
open Frontier.Letter.Physical (daughter indexDecidable stopDecidable mem_below)
open Shield.Lattice (Regular size size_pos size_later point point_eq position_mem pixel_near
  center_mem centerAt_eq loc axis_dist)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile mem_tile width)
open Recovery.Layer.Band.Tree (tile_combine child combine)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m j k ℓ N l r : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {x : L.Index} {z : Site} {E : Finset (ℕ × Site)}

variable (A : Finset L.Index) (E : Finset (ℕ × Site))


variable (ℓ N : ℕ) (hl : Regular L)
    (hd : (A : Set L.Index).Pairwise fun i j =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (hn : ∀ x ∈ A, ∃ i, x = Sum.inr i)

local notation "π₀" => placement A E ℓ N hl hd hn
local notation "w₀" => size m ℓ N

open Frontier.Letter (Attached)
variable {b : ℝ} {D : ℕ} (W : ℕ → Finset Site) (hb : 2 ≤ b)
local notation "G₀" => fun i => grid (W i) (w₀ (i+1)) b (size_pos m ℓ N (i+1)) hb

private theorem change_image {I U : Type} {a b : DecidableEq U} (f : I → U) (s : Finset I) :
    @Finset.image I U a f s = @Finset.image I U b f s := by
  cases Subsingleton.elim a b
  rfl

theorem transfer {M X : Type} {R : Register X} {P : Placement R M}
    {V : Finset X} {G : Mesh X} {s t : ℝ}
    (h : Attached G.touch (G.around (R.current j)) V)
    (f : X → M) (ht : P.layer j = V.image f)
    (hc : ∀ x ∈ V, P.pos (f x) = G.center x)
    (hh : ∀ e, dist (P.pos e) (G.center (P.cell j e)) ≤ s)
    (hs : 0 ≤ s) (h₁ : G.radius + s ≤ t) :
    Attached (P.contacts j t) (P.starts j t) (P.layer j) := by
  rw [ht]
  refine h.map_sites _ ?_ ?_
  · intro x hx hy
    obtain ⟨z,hz,ha⟩ := mem_biUnion.mp hy
    refine mem_filter.mpr ⟨ht.symm ▸ mem_image_of_mem _ hx,z,hz,?_⟩
    intro e he
    subst z
    have hu := hh e
    rw [dist_comm] at hu
    have hv := (mem_filter.mp ha).2
    rw [dist_comm] at hv
    rw [hc x hx]
    exact (dist_triangle _ _ _).trans ((add_le_add hv hu).trans h₁)
  intro x hx y hy hxy
  refine mem_filter.mpr ⟨ht.symm ▸ mem_image_of_mem _ hy,?_⟩
  rw [hc x hx,hc y hy,dist_comm]
  exact (mem_filter.mp hxy).2.trans ((le_add_of_nonneg_right hs).trans h₁)

set_option maxHeartbeats 900000 in
theorem attached (hD : b+1 ≤ D) (j : ℕ)
    (h : Attached ((G₀) j).touch (((G₀) j).around ((register A E).current j)) (arrivals E j)) :
    Attached ((π₀).contacts j (D*w₀ (j+1))) ((π₀).starts j (D*w₀ (j+1))) ((π₀).layer j) := by
  rcases ((π₀).layer j).eq_empty_or_nonempty with he|⟨d,_⟩
  · intro U hu hn
    rw [he] at hu
    exact (hn.ne_empty (subset_empty.mp hu)).elim
  have ht₀ := marked_layer A E ℓ N hl hd hn j d
  have hp := size_pos m ℓ N (j+1)
  have h₁ : b*w₀ (j+1) + w₀ (j+1)/2 ≤ D*w₀ (j+1) := by
    linarith only [hp,mul_le_mul_of_nonneg_right hD hp.le]
  exact transfer h (mark A E d j) (ht₀.trans (change_image ..))
    (at_center A E ℓ N hl hd hn j d) (held A E ℓ N hl hd hn j) (half_pos hp).le h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
