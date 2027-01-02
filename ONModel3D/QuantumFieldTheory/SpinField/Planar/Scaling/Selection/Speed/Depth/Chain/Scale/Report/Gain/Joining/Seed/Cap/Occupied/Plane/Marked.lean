module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Omit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Zone.Volume
import Mathlib.Tactic.Positivity

/-! The two orders of the initial visit use one occupied root set and one cubic root charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical Finset
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Occupied.Mirror (district distant)
open Kelvin (anchor)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F : Frame κ} {U : ℝ} {K m R N n β : ℕ} {i z : Site}
    {V X : Finset Site} {v : Lens.View F (anchor z N) (Kelvin.size m R N).val}

local notation "ρ₀" => Subtype.val (Kelvin.size m R N)
local notation "μ₀" => Recovery.Letter.Bump.mesh
local notation "δ₀" => 2*(Lens.depth F U+1)

theorem marked_count (F : Frame κ) (U : ℝ) (K m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ R N n : ℕ, ∀ hn : 0 < n, n ≤ 96*width N →
      ∀ (z : Site) (V : Finset Site) (v : Lens.View F (anchor z N) (Kelvin.size m R N).val),
        ((marked hn N (deleted V z K m R) v U).card : ℝ) ≤ C * Energy.volume R := by
  obtain ⟨C,hC,h⟩ := pole_volume F U
  have hq : 0 ≤ Square.price K m := by unfold Square.price; positivity
  refine ⟨C + Square.price K m,hC.trans (le_add_of_nonneg_right hq),?_⟩
  intro R N n hn hw z V v
  unfold marked
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,add_mul]
  exact add_le_add (h m R N n hn hw v) (deleted_price _ V z K m R)

theorem marked_covered (M : Projection.Registration.Model F) (side : Bool) (U : ℝ)
    {c : Point 2} {r : ℝ} (v : Lens.View F c r)
    (hn : 0 < n) (N : ℕ) (X : Finset Site) :
    Zone.Covers (Zone.obstacle v M U side Projection.Registration.vacuum) (marked hn N X v U) :=
  (pole_cover v M U side hn).mono subset_union_left

theorem marked_distant {M : Projection.Registration.Model F} (hr : M.radius = 24)
    (side : Bool) (hn : 0 < n) (N : ℕ) (X : Finset Site)
    {c : Point 2} {r : ℝ} (v : Lens.View F c r) (U : ℝ)
    {S : Finset (Atlas.Cell n)} (hs : Disjoint S (marked hn N X v U)) :
    Zone.Distant M (Zone.obstacle v M U side Projection.Registration.vacuum)
      (1/(n:ℝ)) S :=
  pole_distant side hr (hs.mono_right subset_union_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
