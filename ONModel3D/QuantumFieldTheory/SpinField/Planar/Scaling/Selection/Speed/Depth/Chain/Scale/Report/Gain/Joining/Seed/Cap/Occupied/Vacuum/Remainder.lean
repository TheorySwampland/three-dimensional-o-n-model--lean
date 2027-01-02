module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Send
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Rectangle

/-! Split a deletion exactly into the surviving positions of touched cells and the untouched cells. Both sides use the original placement and gain. -/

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
    {o : F.Tables} {l : Grade.Gain F o} (h : Plane.Priced l θ G b M)
local notation "r₀" => Subtype.val (scale G ℓ)
local notation "E₀" => Acceleration.Support.Space G (r₀/2) r₀ {0}
local notation "empty₀" => Acceleration.Support.point θ (unit G (r₀/2) r₀ {0})
local notation "Q₀" => Mirror.pack ℓ θ hA hu L

open Spherical.Atlas (Cell)
open Spherical.Pressure
open Spherical.Pressure.Geometry (active)
open Spherical.Projection.Coupling (compatible)
variable {n : ℕ} {F' : Frame κ} {v₀ R : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : U →L[ℝ] Mass F' v₀) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ R) (m : ℕ) (p : ℝ) (k₀ : ℕ)
    (ι : Site → Cell n) (Y : ↥V → Acceleration.Support.Space G ((scale G ℓ).val/2) (scale G ℓ).val {0})

local notation "W₀" => Spherical.Projection.Carrier.Common (Mass F' v₀)
local notation "fee₀" => Spherical.Projection.Price.weight m p (4*k₀)
local notation "α" => (1/(n:ℝ))

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


open Real (exp)
variable {η : Wide} {ξ d q : ℝ} {K : ℕ}
    (hn : 0 < n) (h₁ : (1/(n:ℝ)) ≤ 1/8) (hd : ∀ i, 16*(1/(n:ℝ)) ≤ (L.scale i).val)
    (hι : ∀ j, (V.filter (fun i => ι i = j)).card ≤ K)
local notation "D₀" => h.send α
local notation "F₁" => piece ℓ hA hu L D₀ θ Y

def residue {J : Type} [DecidableEq J] (ι : Site → J) (V X : Finset Site) :=
  (V \ X).filter fun i => ι i ∈ X.image ι

def outside {J : Type} [DecidableEq J] (ι : Site → J) (V X : Finset Site) :=
  V.filter fun i => ι i ∉ X.image ι

theorem split_domain {J : Type} [DecidableEq J] (ι : Site → J) (V X : Finset Site) :
    residue ι V X ∪ outside ι V X = V \ X := by
  refine Finset.ext fun i => ?_
  rw [mem_union,residue,outside,mem_filter,mem_filter,mem_sdiff]
  constructor
  · rintro (h|h)
    · exact h.1
    exact ⟨h.1,fun hi => h.2 (mem_image_of_mem ι hi)⟩
  intro h
  by_cases he : ι i ∈ X.image ι
  · exact .inl ⟨h,he⟩
  exact .inr ⟨h.1,he⟩

theorem apart_domain {J : Type} [DecidableEq J] (ι : Site → J) (V X : Finset Site) :
    Disjoint (residue ι V X) (outside ι V X) :=
  disjoint_left.mpr fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2

include hι in
theorem residue_bound (X : Finset Site) :
    (residue ι V X).card ≤ K * (X.image ι).card := by
  let C := fun j => V.filter fun i => ι i = j
  have he : residue ι V X ⊆ (X.image ι).biUnion C := by
    intro i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨ι i,hj,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,rfl⟩⟩
  refine (card_le_card he).trans (card_biUnion_le.trans
    ((sum_le_sum fun j _ => hι j).trans_eq ?_))
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem deleted_value (r : ℝ) (X : Finset Site) :
    lift M (Grid.Reading.step_pos hn) r (∑ A ∈ (V \ X).powerset, F₁ A) =
      lift M (Grid.Reading.step_pos hn) r (∑ A ∈ (residue ι V X).powerset, F₁ A) *
      lift M (Grid.Reading.step_pos hn) r (∑ A ∈ (outside ι V X).powerset, F₁ A) := by
  rw [← split_domain ι V X,Shield.Final.rectangle (apart_domain ι V X),map_sum,map_sum,
    map_sum,sum_mul]
  refine sum_congr rfl fun A hA₁ => ?_
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun B hB => ?_
  exact piece_product ℓ hA hu L D₀ (Grid.Reading.step_pos hn) (h.send_point _)
    (fun hT => h.send_test hT _) r Y
    (Disjoint.mono (mem_powerset.mp hA₁) (mem_powerset.mp hB) (apart_domain ι V X))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
