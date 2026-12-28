module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion

/-! Local moment bounds for both Taylor corrections. At every root
the quadratic correction is odd and the remainder is centered. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open Mesh Response
open Response.Root (Scale price residual_control smooth_quadratic smooth_remainder residual_odd)

variable {ν : Grid.Law} {k n : ℕ} {h d C : ℝ} {A : Potential}

theorem quadratic (s : Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (x : Site) :
    let X := correctionArray ν W H k d A Flux.quadratic h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth d h)
    let B := Local.cost 1 d (price W k 1 (24*C)) 24 h
    Local.Reading ν r X B ∧ Local.Odd r X B := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control hν W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_quadratic _ o) (hv.quadratic_bound o (by positivity))
  exact ⟨hc.reading, hc.odd (residual_odd hν W H k n h (Mesh.depth d h) o hv.smooth)⟩

theorem remainder (s : Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity A)) C) (x : Site) :
    let X := correctionArray ν W H k d A Flux.remainder h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth d h)
    let B := Local.cost 2 d (price W k 2 (24*C)) 24 h
    Local.Reading ν r X B ∧ Local.Centered ν r X B := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control hν W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_remainder hv.smooth o) (hv.remainder_bound o (by positivity))
  exact ⟨hc.reading, hc.centered⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
