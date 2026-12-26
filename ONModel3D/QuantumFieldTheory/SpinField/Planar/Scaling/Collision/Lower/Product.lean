module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! Two ordered short windows and their single-leg product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (Stage)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Ring (avg)

/-- In the product term each kernel divides exactly the leg depending
on its own site. Both terms use the same ordered pair of averages. -/
theorem double_product_at (Γ : Ring.Gauge) (s r : ℝ) (a : Stage) (F : Site → Site → ℝ) (G H : Site → ℝ) :
    Cloud.sum (shortAt Γ s a) (fun i => Cloud.sum (shortAt Γ r a) (F i)) -
      Cloud.sum (shortAt Γ s a) G * Cloud.sum (shortAt Γ r a) H =
    avg a.2 (zoneAt Γ s).center (zoneAt Γ s).width (fun i =>
      avg a.2 (zoneAt Γ r).center (zoneAt Γ r).width (fun j =>
        F i j / Γ.kernel 0 (point a.2 i) / Γ.kernel 0 (point a.2 j) -
        G i / Γ.kernel 0 (point a.2 i) * (H j / Γ.kernel 0 (point a.2 j)))) := by
  rw [sum_double_at, sum_short_at, sum_short_at]
  simp only [Ring.avg_sub, Ring.avg_const_mul, Ring.avg_mul]

theorem double_product (Δ s r : ℝ) (a : Stage) (F : Site → Site → ℝ) (G H : Site → ℝ) :
    Cloud.sum (short Δ s a) (fun i => Cloud.sum (short Δ r a) (F i)) -
      Cloud.sum (short Δ s a) G * Cloud.sum (short Δ r a) H =
    avg a.2 (zone Δ s).center (zone Δ s).width (fun i =>
      avg a.2 (zone Δ r).center (zone Δ r).width (fun j =>
        F i j / powerKernel Δ 0 (point a.2 i) / powerKernel Δ 0 (point a.2 j) -
        G i / powerKernel Δ 0 (point a.2 i) * (H j / powerKernel Δ 0 (point a.2 j)))) :=
  double_product_at (Ring.homogeneous Δ) s r a F G H

/-- Forget the inner radius while retaining the splitting stage paired
with the outer radius. -/
theorem outer_stage : Tendsto (fun p : ℝ × ℝ × Stage => (p.1,p.2.2)) double phase := by
  intro s hs
  exact (mem_curry_iff.mp hs).mono fun _ ha => stage_limit.eventually ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
