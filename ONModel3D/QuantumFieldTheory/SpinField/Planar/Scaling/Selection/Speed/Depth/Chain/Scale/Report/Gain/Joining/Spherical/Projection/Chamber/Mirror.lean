module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Guide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Spatial

/-! Reflect the projected pressure derivative using the actual
change of chart on every active support, including non-singletons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open Pressure.Grid (canvas)
open Tower
open scoped Classical

variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace W] {ε H k a : ℝ} {n b m : ℕ} (ha : 0 ≤ a)
    (A : ∀ n, Cell n → W →L[ℝ] sheet ε)
    (hA : ∀ n i, ‖A n i‖ ≤ H) (hk : 1+H ≤ k)

local notation "C" => State W (sheet ε)
local notation "V" => Pressure.Grid.Body

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Registration (Model)
open Network Network.Flow
open Slot (Mass)
open Pressure.Grid.Orbit (spatial)

variable {κ : Type} {F : Frame κ} {u : ℝ}
    (o : Projection.Section (Mass F u) W) (h : ε^2 = 1) (z : ℝ)
    (T : ∀ l, Pressure.Grid.Body (l*b) ha (Carrier.Common (Mass F u)) →L[ℝ]
      Pressure.Grid.Body l ha (Carrier.Common (Mass F u)))

local notation "J" => Carrier.Common (Mass F u)
local notation "sites" => field ha A hA hk
local notation "advance" => slope ha A hA hk (split o h) z T

def permutation (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ε : ℝ) (l : ℕ) :
    Canvas.Reversal (canvas l ha) (fun _ => State W (sheet ε)) Cell.mirror :=
  reverse (canvas l ha) (spatial l ha ℝ).valid

theorem step_natural {i l : ℕ} (e : i = l*b)
    (hT : ∀ x, T l ((spatial (l*b) ha (Mass F u)).isometry x) =
      (spatial l ha (Mass F u)).isometry (T l x))
    (x : (sites i).V) :
    Guide.step sites advance e ((permutation ha W ε i).isometry x) =
      (permutation ha W ε l).isometry (Guide.step sites advance e x) := by
  subst i
  exact natural (spatial (l*b) ha (Mass F u)) (permutation ha W ε (l*b))
    (spatial l ha (Mass F u)) (permutation ha W ε l) (split o h)
    (fun _ _ => include_reflect o h) (fun _ _ => compress_reflect o h)
    (T l) hT z x

def reflected {c a₀ τ : ℝ} (t : Tower.Path b m c a₀ τ)
    (hT : ∀ i : Fin m, let l := t.n i.succ
      ∀ x, T l ((spatial (l*b) ha (Mass F u)).isometry x) =
        (spatial l ha (Mass F u)).isometry (T l x)) :
    Projection.Orientation.Reflected sites advance t where
  turn i := permutation ha W ε (t.n i)
  port i := port_compatible (A (t.n i)) (hA (t.n i)) hk _ (spatial (t.n i) ha ℝ).valid
  natural i := step_natural ha A hA hk o h z T (t.next i) (hT i)

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
