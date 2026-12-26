module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Transfer

/-! Placing a lattice pair at its physical coordinates and sampling it
again preserves both sites. The two mass factors converge separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Critical Scaling.Collision Filter
open Gram (f)
open scoped Topology

theorem place_site (k : ℕ) (x : Site) : Quad.site k (point k x) = x := by
  funext i
  change ⌊(Sample.step k).val * (x i : ℝ) / (Sample.step k).val⌋ = x i
  rw [mul_comm, mul_div_cancel_right₀ _ (Sample.step k).property.ne', Int.floor_intCast]

theorem grid_pair (ν : State) (z : UnitFn) (k : ℕ) (a b : Slot) :
    f (Gram.read ν z k) (place k a) (place k b) =
      (z (Sample.step k)).val^4 * Split.U ν a.1 a.2 b.1 b.2 := by
  change (z (Sample.step k)).val^4 *
    (siteMoment ν [Quad.site k (point k a.1), Quad.site k (point k a.2)]
      [Quad.site k (point k b.1), Quad.site k (point k b.2)]).re = _
  simp only [place_site, Sample.site_eq]

theorem step_limit : Tendsto Sample.step atTop atBot :=
  Scaling.Collision.Fusion.step_tendsto.comp (tendsto_add_atTop_nat 1)

theorem total_limit {Y : Tests} (hy : Good Y) :
    Tendsto (fun k => total k Y) atTop (𝓝 1) := by
  have h (i : Fin 2) : Tendsto (fun k => gridMass (Sample.step k) (Y i)) atTop (𝓝 1) := by
    rw [← (hy i).2.2]
    exact (Scaling.Collision.tendsto_gridMass _).comp step_limit
  simpa only [total, one_mul] using (h 0).mul (h 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
