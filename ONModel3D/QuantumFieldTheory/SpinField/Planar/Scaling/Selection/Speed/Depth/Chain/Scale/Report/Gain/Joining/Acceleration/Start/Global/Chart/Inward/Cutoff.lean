module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Activation

/-! The same spatial choice works with and without a retained cloud. Only the auxiliary centers enter the cutoff, never the graph or value of an inactive letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

open Seed.Cap.Occupied.History (Cloud)
open Spherical.Pressure.Convolution (inventory)

structure Cutoff where
  factor : ℝ
  cloud : Cloud

namespace Cutoff

def bare (C : ℝ) : Cutoff :=
  ⟨C,⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i => i.elim⟩⟩

def fits (L : Cutoff) (a : Cloud) : Prop :=
  ∀ i : L.cloud.I, a.Contains (L.cloud.point i) (L.cloud.height i)

theorem bare_fits (C : ℝ) (a : Cloud) : (bare C).fits a := fun i => Empty.elim i

theorem fits_self (L : Cutoff) : L.fits L.cloud := L.cloud.member

theorem fits.le {L : Cutoff} {a : Cloud} (h : L.fits a) (d : ℝ) (g : Graph) (y : Space) :
    adaptive a d g y ≤ adaptive L.cloud d g y := by
  rw [adaptive,clipped_add,adaptive,clipped_add]
  exact min_le_min le_rfl (clipped_lower (clipped_le ..) fun i =>
    clipped_contains (h i) d y)

theorem bare_adaptive (C d : ℝ) (g : Graph) (y : Space) :
    adaptive (bare C).cloud d g y = reach d g y := by
  have he : clipped (bare C).cloud d y = d := by
    rw [clipped,ite_eq_right]
    exact fun ⟨i⟩ => Empty.elim i
  rw [adaptive,clipped_add,he,min_eq_left (clipped_le ..)]
  rfl

theorem bare_density (C d : ℝ) (g : Graph) (y : Space) :
    adaptiveDensity (bare C).cloud d g y = density d g y := by
  change ((adaptive (bare C).cloud d g y)^3)⁻¹ = _
  rw [bare_adaptive]
  rfl

theorem inventory_radius (h : inventory g = inventory v) (L : Cutoff) (d : ℝ) (y : Space) :
    adaptive L.cloud d g y = adaptive L.cloud d v y := by
  rw [adaptive,adaptive,clipped_add,clipped_add]
  exact congrArg (min · _) (reach_inventory h d y)

theorem apart_radius {u : Graph} (h : inventory g = inventory v + inventory u)
    (hf : ∀ i, d ≤ dist y (u.point i)) (L : Cutoff) :
    adaptive L.cloud d g y = adaptive L.cloud d v y := by
  rw [adaptive,adaptive,clipped_add,clipped_add]
  exact congrArg (min · _) (reach_separate h hf)

end Cutoff

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
