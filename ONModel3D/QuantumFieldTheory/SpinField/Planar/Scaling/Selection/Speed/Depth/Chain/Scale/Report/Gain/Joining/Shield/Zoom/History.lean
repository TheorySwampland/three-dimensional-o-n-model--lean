module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Payment
import Mathlib.Tactic.Positivity

/-! Take the ordered attachment forest of the actual physical
registrations, retaining its positions, birth levels, and costs. -/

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


open Frontier.Letter (Forest Length)

theorem history (hm : 0 < m)
    {a : ℕ → ℕ} (ha : ∀ j, (arrivals E j).card ≤ D * a j)
    (hD : b+1 ≤ D)
    (h : ∀ j, Attached ((G₀) j).touch (((G₀) j).around ((register A E).current j))
      (arrivals E j)) :
    ∃ F : Forest (↥A ⊕ ↥E), ∃ H : Length F a D,
      F.pos = (π₀).pos ∧ F.event = (π₀).event ∧ F.birth = (π₀).birth ∧
      H.scale = fun j => w₀ (j+1) := by
  obtain ⟨F,_,_,hp,he,hb',hh⟩ := (π₀).forest (l := fun i => D*w₀ (i+1))
    (fun j => attached A E ℓ N hl hd hn W hb hD j (h j))
  refine ⟨F,⟨fun i => w₀ (i+1),fun _ => size_pos ..,?_,?_,hh⟩,hp,he,hb',rfl⟩
  · intro j
    rw [size_later m ℓ N (j+1) 1,pow_one,mul_comm]
    exact mul_le_mul_of_nonneg_left
      (show 2 ≤ (width m:ℝ) by exact_mod_cast (show 2 ≤ width m by unfold width; omega))
      (size_pos ..).le
  intro j
  rw [Forest.present,he,hb']
  exact (layer_count A E ℓ N hl hd hn j).trans (ha j)

open Shield.Lattice (Space)
variable {F : Forest (↥A ⊕ ↥E)}
    (hp : F.pos = (placement A E ℓ N hl hd hn).pos) (he : F.event = (placement A E ℓ N hl hd hn).event)

include hp he in
theorem start_place (hc : Cluster L ℓ N A l) (hx : x ∈ A)
    {y : ↥A ⊕ ↥E} (hy : y ∉ F.event) :
    dist (F.pos y) (point L ℓ N x) ≤ w₀ l := by
  rw [hp]
  cases y with
  | inl i =>
    change dist (Shield.Lattice.axis _ (L.position ℓ i.val)) _ ≤ _
    rw [point_eq]
    exact hc.diameter _ i.property _ hx
  | inr i =>
    rw [he] at hy
    exact (hy (mem_image.mpr ⟨i,mem_univ _,rfl⟩)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
