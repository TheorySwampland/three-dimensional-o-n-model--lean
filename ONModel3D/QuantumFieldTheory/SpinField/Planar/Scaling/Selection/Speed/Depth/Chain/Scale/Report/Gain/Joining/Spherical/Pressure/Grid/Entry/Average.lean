module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Location

/-! Choose a physical representative by averaging the internal and spatial
involutions on the graph measures. Their actions commute. -/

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
    {n b k : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {i : Finset (Cell n)}
    (T : U →L[ℝ] U) (f : Finset (Cell n) → (Cell n → U) → N Graph)

set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 150000

local notation "turn" => Orientation.low n U
local notation "σ" => Projection.bundle (fun _ : Cell n => T)
local notation "X" => (Cell n → U)
local notation "θ" => (1/(n:ℝ))

def inside (i : Finset (Cell n)) (x : X) :=
  (2:ℝ)⁻¹ • (f i x + neg (f i ((σ) x)))

def average (i : Finset (Cell n)) (x : X) :=
  (2:ℝ)⁻¹ • (inside T f i x + reflect (inside T f (mirror i) ((turn) x)))

theorem turn_average (i : Finset (Cell n)) (x : X) :
    reflect (average T f (mirror i) x) = average T f i ((turn) x) := by
  rw [average,average,map_smul,map_add,Reflected.twice,mirror_twice,
    Orientation.twice,add_comm]

variable (h : Function.Involutive T)

include h

theorem spin_inside (i : Finset (Cell n)) (x : X) :
    neg (inside T f i x) = inside T f i ((σ) x) := by
  have he : (σ) ((σ) x) = x := funext fun j => h (x j)
  rw [inside,inside,map_smul,map_add,Coupling.neg_twice,he,add_comm]

theorem spin_average (i : Finset (Cell n)) (x : X) :
    neg (average T f i x) = average T f i ((σ) x) := by
  rw [average,average,map_smul,map_add,← Reflected.commute,spin_inside T f h,spin_inside T f h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry
end
