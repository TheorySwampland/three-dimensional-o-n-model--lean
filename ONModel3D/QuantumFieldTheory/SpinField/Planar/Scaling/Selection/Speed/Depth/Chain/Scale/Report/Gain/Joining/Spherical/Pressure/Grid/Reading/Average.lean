module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Placement

/-! The class offered on each first component is the mean over the two labels
for that component. Away from points it equals the original class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)


attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {u : Cluster (n*b)} (r : ℝ)

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "ε" => (step_pos (Nat.mul_pos w.width w.positive))
local notation "λ₀" => (step_pos w.width)
variable (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E)

local notation "G₀" => blocks (contact (n*b) A ha)
local notation "S₀" => active (n*b) A ha

def average (w : Stage M E U n b ha c D B) (a : Bool → Anchor (n*b)) (r : ℝ)
    (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E) (u : Cluster (n*b)) :=
  (2:ℝ)⁻¹ • (lift M (step_pos w.width) r (total (placed (Draw.stage w a false) z u)) +
    lift M (step_pos w.width) r (total (placed (Draw.stage w a true) z u)))

private theorem half_add_self (M : Model F) (r : ℝ) (x : Convolution.Space M r) :
    (2:ℝ)⁻¹ • (x+x) = x := by
  rw [← two_smul ℝ,inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0)]

include x in
theorem average_point (i : Cell (n*b)) :
    average w a r z {.inl {i}} = lift M λ₀ r (total (w.point i (z (.inl {i})))) := by
  rw [average,placed_one x,placed_one x]
  exact half_add_self M r _

variable (hz : ∀ j ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha),
      Carried (M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (Cost.visible j)) (total (z j)))

include hz in
theorem average_other (hu : u ∈ source n b A ha) (h : ∀ i : Cell (n*b), u ≠ {.inl {i}}) :
    average w a r z u = before w r z u := by
  have he (e : Bool) : lift M λ₀ r (total (placed (Draw.stage w a e) z u)) =
      before w r z u := (unchanged (Draw.stage w a e) r z hz hu h).2
  rw [average,he false,he true,half_add_self]

include x hz in
theorem average_near (hp : ∀ i : Cell (n*b), Carried (near M n {i})
    (total (w.point i (z (.inl {i}))))) (hu : u ∈ source n b A ha) :
    Convolution.Localized M r (near M n (unionChild u)) (average w a r z u) := by
  have h (e : Bool) := located x (Draw.stage w a e) z hz hp hu
  exact ((h false).localized M λ₀ r).add ((h true).localized M λ₀ r) |>.smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
