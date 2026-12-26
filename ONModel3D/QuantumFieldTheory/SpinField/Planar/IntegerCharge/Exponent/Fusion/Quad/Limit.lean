module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Moment

/-! Sample all fixed separated points in the same dyadic mesh.
The two-point reading uses the full grid limit in the prescribed unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {x y u v : Point 2}

private theorem site_tendsto (x : Point 2) :
    Tendsto (fun j => Harmonic.Spatial.point (j + 3) (site j x)) atTop (𝓝 x) :=
  Harmonic.Spatial.grid_limit (tendsto_add_atTop_nat 3) tendsto_const_nhds

theorem four_limit (h : Data ν S z μ Δ α) (hc : Cross x y u v) (hx : x ≠ y) (hu : u ≠ v) :
    Tendsto (fun j => four ν z j x y u v) atTop (𝓝 (F ν z x y u v)) := by
  rw [exact_list h hc hx hu]
  have ht := Spot.tendsto_list_read h.toInput (hc.nodup hx hu)
    (tendsto_add_atTop_nat 3) (x := site) (fun q _ => site_tendsto q)
  simpa only [four, Sample.step, List.map_cons, List.map_nil, Sample.site_eq,
    show [x,y].length + [u,v].length = 4 from rfl] using ht

theorem row_limit (h : Data ν S z μ Δ α) (hx : x ≠ u) :
    Tendsto (fun j => row ν z j x u) atTop (𝓝 (powerKernel Δ x u)) :=
  h.grid x u hx Sample.step (Harmonic.Magnetic.vanishing (tendsto_add_atTop_nat 3))
    (fun j => site j x) (fun j => site j u) (site_tendsto x) (site_tendsto u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
