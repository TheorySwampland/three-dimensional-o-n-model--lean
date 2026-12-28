module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Reading

/-!
# Two-sided exterior prediction on a conformal magnetic cluster law

Assume covariance of the finite magnetic records under similarities
and inversion on this law. A pole at the geometric mean of the two
radii converts the inner and outer records into two separated bounded
records. The only lattice input is maximal correlation of two cubes.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball

open Critical NonGaussian Stress Scaling MeasureTheory Filter
open UniqueCFT.Kelvin (inv)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {p : RealTest} {r s Δ : ℝ}

/-- A square-root power of the radius ratio, uniform in the scaling
dimension and the choice of magnetic unit. -/
theorem maximal {ι : Type*} {l : Filter ι} [l.NeBot] {b : ι → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hb : Tendsto b l atBot) (h : Tendsto (fun i => law ν S z (b i)) l (𝓝 μ))
    (hc : ConformalLaw μ Δ) (hr : 0 < r) (hs : 0 < s) :
    Separated μ (core r) (outside s) (4200 * Real.sqrt (r/s)) := by
  let t := Real.sqrt (r/s)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hr hs)
  rcases le_total 1 (4200*t) with hu|hu
  · exact fun _ _ _ _ hx hy => (Cross.one hx hy).mono hu
  have ht' : t ≤ 1/2 := by linarith only [hu]
  have hd : 8 * ((4:ℝ) + 3) ≤ ‖inv (pole t)‖ := by
    rw [center_distance ht,← one_div,le_div_iff₀ ht]
    linarith only [hu]
  have hp := (separated hν hS hb h (by norm_num : (0:ℝ) ≤ 4) hd).swap
  have hu' : IsClosed (core r) := isClosed_le continuous_norm continuous_const
  have hv' : IsClosed (outside s) := isClosed_le continuous_const continuous_norm
  have he : t^2 = r/s := Real.sq_sqrt (div_pos hr hs).le
  have hh := hp.pull hc hu' hv' (inv_pos.mpr hs)
    (core_image hs ht ht' he) (outside_image hs ht ht')
  rw [center_distance ht,div_inv_eq_mul,show (600:ℝ)*(4+3) = 4200 by norm_num] at hh
  exact hh

theorem cluster (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : μ ∈ clusterLaws ν S p) (hc : ConformalLaw μ Δ) (hr : 0 < r) (hs : 0 < s) :
    Separated μ (core r) (outside s) (4200 * Real.sqrt (r/s)) := by
  obtain ⟨a,ha,hl⟩ := h
  have hu : Tendsto a atTop atBot := tendsto_atBot.mpr fun b =>
    (ha.eventually_le_const b.property).mono fun _ hb => hb
  exact maximal hν hS hu hl hc hr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth.Exterior.Ball
end
