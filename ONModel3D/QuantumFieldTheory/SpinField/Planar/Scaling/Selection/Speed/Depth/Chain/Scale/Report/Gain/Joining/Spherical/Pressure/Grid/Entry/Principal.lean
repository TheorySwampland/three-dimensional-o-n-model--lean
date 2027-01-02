module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Store
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Mass

/-! Recover the leading singleton in the original graph units.
Both involutions commute with this recovery before passing to the quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry

open Finset Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (mirror mirror_twice)
open Pressure.Convolution (Carried lift reversal reversal_lift)
open Reflected (reflect)
open Polarity (neg)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u s r δ B : ℝ}
    {n : ℕ} {A : ℝ}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

open Pressure.Geometry (active)
open Grid.Orbit (mirror_live mirror_card spatial spatial_at)
open Slot (Mass)
open Grid.Actual (enter enter_read enter_mem enter_turn enter_spin)
open Chamber (each each_at)
open Coupling (spin compatible Natural)

variable (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)
    (ha : 0 ≤ A) (b : ℕ) (p : ℝ) (k : ℕ)
local notation "W" => Spherical.Projection.Carrier.Common (Mass F' u)
local notation "fee₀" => Price.weight b p (4*k)

open Spherical.Projection.Carrier (total)

variable (J : (Cell n → U) →L[ℝ] Body n ha (Spherical.Projection.Carrier.Common (Mass F' u)))

def principal (i : Finset (Cell n)) : X →L[ℝ] N Graph :=
  (Last.send (E := Mass F' u) ha b p k i).comp J

theorem principal_apply (i : Finset (Cell n)) (x : X) :
    principal ha b p k J i x =
      ((fee₀) i.card)⁻¹ • total (Record.coordinate i (J x)) := rfl

theorem principal_supported {a : ℝ} {η : Wide} {ρ : Critical.Spacing}
    (x : X) (hi : Record.coordinate i (J x) ∈ compatible M a δ η ρ S P i) :
    Carried (M.Valid Cell.center θ i) (principal ha b p k J i x) :=
  (Carried.of_fixed hi.1).smul _

theorem principal_spin (x : X) (hi : i ∈ active n A ha)
    (h : each (canvas n ha) (spin (F' := F') (u := u)).toContinuousLinearEquiv.toContinuousLinearMap
      (J x) = J ((σ) x)) :
    principal ha b p k J i ((σ) x) = neg (principal ha b p k J i x) := by
  have he : Record.coordinate i (J ((σ) x)) = spin (Record.coordinate i (J x)) := by
    rw [← h]
    exact each_at _ _ _ hi
  rw [principal_apply,principal_apply,he,Coupling.spin_total,map_smul]

theorem principal_turn (x : X) (hi : i ∈ active n A ha)
    (h : (spatial n ha (Mass F' u)).isometry (J x) = J ((turn) x)) :
    principal ha b p k J (mirror i) ((turn) x) = reflect (principal ha b p k J i x) := by
  rw [principal_apply,principal_apply,← h,spatial_at _ (mirror_live hi),mirror_twice,
    mirror_card,Reflected.change_total,map_smul]
  rfl

def residual (i : Finset (Cell n)) (x : X) : N Graph :=
  f i x - principal ha b p k J i x

theorem unscale_store (M : Model F) (r : ℝ) (hn : 0 < n) (hb : 1 ≤ b)
    (hi : i ∈ active n A ha) (x : X) :
    Reading.unscale M r hn b p k i (Record.coordinate i (store T f S P ha b p k x)) =
      lift M (Reading.step_pos hn) r (average T f i x) := by
  have h₀ := Spherical.Projection.Carrier.positive
    (by exact_mod_cast hb : 1 ≤ (b:ℝ)) p k i.card
  rw [coordinate T f S P ha b p k hi,Reading.unscale,LinearMap.smul_apply,LinearMap.comp_apply]
  change _ • lift M (Reading.step_pos hn) r (total (enter S P i _)) = _
  rw [enter_read,map_smul,inv_smul_smul₀ h₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
