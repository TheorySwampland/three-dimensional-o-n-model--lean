module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Activation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Merge

/-! Restrict the same microscopic input by an arbitrary subset of sites, including when a cell contains both retained and discarded sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum

open Finset Network Network.Flow Spherical
open Spherical.Projection.Registration (Model vacuum)
open Spherical.Mixed (Graph)
open Spherical.Pressure.Convolution
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank)
open Letter.Period.Magnetic.Placement (Layout stack place)
open Slot (Mass Local point)
open scoped Classical

variable {κ : Type} {F G : Frame κ}
    {u b s r c : ℝ} {θ : Wide} {k : ℕ} {V : Finset Site} {M : Model F}

local notation "north₀" => Graph.single Atlas.north Atlas.north_norm
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

open Acceleration.Support (toSlot unit)
open Slot (scale)
variable (ℓ : ℕ) (hA : 1 ≤ G.protect) (hu : (scale G ℓ).val/2 < 1/2)
    (L : Layout G ((scale G ℓ).val/2) b V.card)
    (D : Mass G b →L[ℝ] N Graph)
local notation "r₀" => Subtype.val (scale G ℓ)
local notation "E₀" => Acceleration.Support.Space G (r₀/2) r₀ {0}
local notation "empty₀" => Acceleration.Support.point θ (unit G (r₀/2) r₀ {0})
local notation "Q₀" => Mirror.pack ℓ θ hA hu L

variable (Y : ↥V → Acceleration.Support.Space G ((scale G ℓ).val/2) (scale G ℓ).val {0})
    (U : Finset Site)
local notation "F₀" => piece ℓ hA hu L D θ

def retain (U : Finset Site) (Y : ↥V → E₀) (i : ↥V) := if i.val ∈ U then Y i else 0

theorem retained_piece {X : Finset Site} (hX : X ⊆ V) :
    F₀ (retain ℓ U Y) X = if X ⊆ U then F₀ Y X else 0 := by
  by_cases h : X ⊆ U
  · rw [ite_eq_left h,piece,piece]
    refine congrArg D (congrArg (Q₀) (funext fun i => ?_))
    by_cases hi : i.val ∈ X
    · simp [active_row,hi,retain,h hi]
    simp [active_row,hi]
  obtain ⟨i,hi,hu'⟩ := not_subset.mp h
  rw [ite_eq_right h,piece,← map_zero D]
  refine congrArg D ((Q₀).map_coord_zero ⟨i,hX hi⟩ ?_)
  simp [active_row,retain,hi,hu']

variable {J : Type} [DecidableEq J] (ι : Site → J)

theorem retained_sets :
    grouped ι V (F₀ (retain ℓ U Y)) = grouped ι (V ∩ U) (F₀ Y) := by
  funext i
  have he : splits ι (V ∩ U) i = (splits ι V i).filter (fun X => X ⊆ U) := by
    ext X
    simp only [splits_iff,mem_filter,subset_inter_iff]
    tauto
  rw [grouped,grouped,he,sum_filter]
  exact sum_congr rfl fun X hx => retained_piece ℓ hA hu L D Y U ((splits_iff ι).mp hx).1

theorem unchanged {i : Finset J} (hi : ∀ j ∈ V, ι j ∈ i → j ∈ U) :
    grouped ι V (F₀ (retain ℓ U Y)) i = grouped ι V (F₀ Y) i := by
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨hX,he⟩ := (splits_iff ι).mp hx
  rw [retained_piece ℓ hA hu L D Y U hX]
  exact ite_eq_left fun j hj => hi j (hX hj) (he ▸ mem_image_of_mem ι hj)

theorem absent {i : Finset J} (hi : ¬ i ⊆ (V ∩ U).image ι) :
    grouped ι V (F₀ (retain ℓ U Y)) i = 0 := by
  rw [retained_sets,grouped]
  refine sum_eq_zero fun X hx => ?_
  obtain ⟨hX,he⟩ := (splits_iff ι).mp hx
  exact (hi (he ▸ image_mono ι hX)).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
