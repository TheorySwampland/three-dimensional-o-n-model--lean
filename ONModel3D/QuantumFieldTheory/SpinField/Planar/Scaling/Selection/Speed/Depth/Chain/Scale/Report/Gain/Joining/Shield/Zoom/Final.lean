module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.History
import Mathlib.Tactic.Positivity

/-! A common cap for all prescribed stops and all physically added
positions, with no charge for an unoccupied ancestor above them. -/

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


open Frontier.Letter.Physical.Ancestor (names)
open Frontier.Letter.Initial (cap)
open Shield.Lattice (Space size_strict)
open Real (exp)
variable {B C ρ η₀ : ℝ} {n : ℕ}

def used (m ℓ N : ℕ) (E : Finset (ℕ × Site)) (n : ℕ) (C : ℝ) (y : Space) :=
  ∃ j < n, ∃ z ∈ arrivals E j,
    dist y (Shield.Lattice.axis (size m ℓ N (j+1)) z) ≤ C*size m ℓ N (j+1)

include hl hd hn in
set_option maxHeartbeats 900000 in
theorem final (hm : 0 < m) (hl' : 1 ≤ l) (hc : Cluster L ℓ N A l) (hx : x ∈ A)
    {a : ℕ → ℕ} (ha : ∀ j, (arrivals E j).card ≤ D * a j)
    (hD : b+1 ≤ D)
    (h : ∀ j, Attached ((G₀) j).touch (((G₀) j).around ((register A E).current j))
      (arrivals E j))
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (h₁ : ρ * packingFee 1 ≤ 1/2) (h₂ : ρ * (width m * packingFee 1 : ℕ) ≤ η₀) :
    ∃ l' ≥ l, (∀ y, dist y (point L ℓ N x) ≤ C*w₀ l ∨ used m ℓ N E n C y →
      dist y (point L ℓ N x) ≤ w₀ l') ∧
      cap B ρ (names L ℓ l' A).card ≤
        cap B ρ ((names L ℓ l A).card + overhead D C * packingFee 1) *
        exp (((∑ j ∈ range n, a j : ℕ):ℝ)/2 + η₀*active a n) := by
  obtain ⟨F,H,hp,he,ht,hw⟩ := history A E ℓ N hl hd hn W hb hm ha hD h
  have hu (j : ℕ) (_ : j < n) : H.scale j ≤ w₀ l*(width m:ℝ)^j := by
    rw [hw,← size_later]
    exact (size_strict hm).monotone (by omega)
  have hs (e) (_ : F.birth e < n) (hh : e ∉ F.event) :
      dist (F.pos e) (point L ℓ N x) ≤ C*w₀ l :=
    (start_place A E ℓ N hl hd hn hp he hc hx hh).trans
      (le_mul_of_one_le_left (size_pos ..).le hC)
  have hv : 1 ≤ (width m:ℝ) := Nat.one_le_cast.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  obtain ⟨l',hl₀,hf,hg⟩ := terminal hm hc H hv (zero_le_one.trans hC) hu hs hB hρ h₁
    (by simpa only [Nat.ceil_natCast] using h₂)
  refine ⟨l',hl₀,?_,hg⟩
  intro y hy
  apply hf
  rcases hy with hy|⟨j,hj,z,hz,hy⟩
  · exact .inl hy
  let e : ↥E := ⟨(j,z),arrived.mp hz⟩
  right
  refine ⟨.inr e,?_,?_⟩
  · rw [Frontier.Letter.Forest.past,he,ht]
    exact mem_filter.mpr ⟨mem_image.mpr ⟨e,mem_univ _,rfl⟩,hj⟩
  rw [hp,ht,hw]
  change dist y (loc m ℓ N (Stress.Fixed.Construction.Mesh.Root.Block.center 0
    (Experiment.Layout.radius m ℓ (j+1)) z)) ≤ C*w₀ (j+1)
  rw [centerAt_eq]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
