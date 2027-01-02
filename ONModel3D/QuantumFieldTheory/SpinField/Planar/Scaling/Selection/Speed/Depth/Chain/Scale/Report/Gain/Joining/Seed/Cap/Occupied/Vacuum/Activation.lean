module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Expansion

/-! Keep the activation identity at the level of the complete signed measure. This preserves both the full test and every restriction to a second copy. -/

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

def piece (θ : Wide) (Y : ↥V → E₀) (X : Finset Site) :=
  D (Mirror.pack ℓ θ hA hu L (active_row (θ := θ) ℓ X Y))

theorem activation (Y : ↥V → E₀) :
    (∑ X ∈ V.powerset, Q₀ (active_row (θ := θ) ℓ X Y)) = Q₀ (fun i => empty₀ + Y i) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun T => ?_)
  change N.eval _ (∑ X ∈ V.powerset, Q₀ (active_row (θ := θ) ℓ X Y)) T =
    N.eval _ (Q₀ (fun i => empty₀ + Y i)) T
  rw [map_sum,_root_.sum_apply]
  let O := ((N.eval _).flip T).compContinuousMultilinearMap (Q₀)
  have he := Translation.Reversal.Origin.expand (X := V) O 1 Y (fun _ => empty₀)
  simp only [one_smul,one_pow,one_mul] at he
  exact he.symm

theorem piece_sum (Y : ↥V → E₀) :
    (∑ X ∈ V.powerset, piece ℓ hA hu L D θ Y X) = D (Q₀ (fun i => empty₀ + Y i)) := by
  simp only [piece,← map_sum,activation]

variable (hs : 0 < s)
    (hp : ∀ x : Local G b, D (point θ x) = c ^ count x.val.2 • M.raw s (north₀ x.val))
    (ht : ∀ {f : N Graph → ℝ}, Tested f → Tested (f ∘ D))

include hp in
theorem piece_empty (r : ℝ) (Y : ↥V → E₀) :
    lift M hs r (piece ℓ hA hu L D θ Y ∅) = 1 := by
  rw [piece,pack_row,show indices V ∅ = ∅ from by simp [indices]]
  exact empty_value L hA hu hs D hp r _

include hp ht in
theorem piece_product (r : ℝ) (Y : ↥V → E₀) {X Z : Finset Site} (h : Disjoint X Z) :
    lift M hs r (piece ℓ hA hu L D θ Y (X ∪ Z)) =
      lift M hs r (piece ℓ hA hu L D θ Y X) * lift M hs r (piece ℓ hA hu L D θ Y Z) := by
  simp only [piece,pack_row,indices_union]
  exact masked_product L hA hu hs D hp ht r (indices_disjoint V h) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Vacuum
end
