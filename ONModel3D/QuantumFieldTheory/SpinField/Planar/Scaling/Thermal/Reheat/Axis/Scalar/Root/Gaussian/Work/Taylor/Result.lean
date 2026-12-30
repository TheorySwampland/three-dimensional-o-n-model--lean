module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor.Bound

/-! The two Taylor errors have the required moments, centering and inversion law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor

open Critical Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology ContDiff
open Response
open Response.Root (Bounded Scale correction_bound displacement displacement_le
  measurable_displacement measurable_correction price residual residualWeights smooth_quadratic
  smooth_remainder)
open Stress (position)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity correctionArray)

variable {b : Length.Band} {k n j : ℕ} {A h C : ℝ} {o : Point 2} {v : Point 2 → Point 2}

theorem residual_control
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ)) (hn : 0 < n)
    (hh : 0 < h) (hℓ : 4 ≤ n * h) (hM : 1 ≤ depth A h)
    (hC : 0 ≤ C) (hv : ContDiff ℝ ∞ v)
    (hb : Chain.LocalBound (Flux.rigid v) (Flux.triangle v) o (2 * (h * depth A h)) C j) :
    Reading b (Grid.Net.reach (n*h) (depth A h))
      (residual (XY.freeState b) W H k n h (depth A h) o v) (Local.cost j A (3 * Response.Root.price W k j C) 24 h) := by
  let P := Grid.Net.plan W (XY.freeState b) H k (n*h) (depth A h)
  let V := residualWeights P (Response.Root.displacement H n) h o v

  have hk' : 1 ≤ (k:ℝ) := by linarith only [hk]
  obtain ⟨_,_,hp⟩ := Gaussian.valid W (XY.freeState b) H (n*h) hk' hM
  have hw (t : P.Ω) : Response.Root.Bounded (P.data t) (depth A h)
      (50000 * C * 2 ^ (j+3) * (h * depth A h)^j) (V t) :=
    correction_bound (hp.regular t).center hh hM (displacement_le H hn hℓ t) hC hb
  have hm : ∀ m i b, Measurable fun t => V t m i b :=
    measurable_correction hp.measurable (measurable_displacement H n) hv h o

  have hc := raw_reading (b := b) (V := V) W H hk hℓ hM
    (by positivity : 0 ≤ 50000 * C * 2 ^ (j+3) * (h * depth A h)^j)
    (by positivity : 0 ≤ (k:ℝ)^3) hw hm
  refine hc.smul (by positivity : 0 ≤ (n:ℝ)^3) (le_of_eq ?_)
  unfold Local.cost Local.width Response.Root.price
  dsimp only
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

variable {d : ℝ} {A₀ : Potential}

theorem quadratic (s : Scale n d h) (b : Length.Band)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity A₀)) C) (x : Site) :
    let X := correctionArray (XY.freeState b) W H k d A₀ Flux.quadratic h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth d h)
    let B := Local.cost 1 d (3 * Response.Root.price W k 1 (24*C)) 24 h
    Reading b r X B ∧ ∀ σ, X (σ ∘ Neg.neg) = -X σ := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control (b := b) W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_quadratic _ o) (hv.quadratic_bound o (by positivity))
  exact ⟨hc,residual_odd (Detect.Row.of_band b) W H k n h (Mesh.depth d h) o hv.smooth⟩

theorem remainder (s : Scale n d h) (b : Length.Band)
    (W : Grid.Window) (H : Grid.Marks) (hk : 4 ≤ (k : ℝ))
    (hv : Flux.Regular (Flux.field (velocity A₀)) C) (x : Site) :
    let X := correctionArray (XY.freeState b) W H k d A₀ Flux.remainder h n x
    let r := Grid.Net.reach (n*h) (Mesh.depth d h)
    let B := Local.cost 2 d (3 * Response.Root.price W k 2 (24*C)) 24 h
    Reading b r X B := by
  let o := position (mesh n) x
  have hC := hv.pos
  have hh := s.spacing
  have hM := s.depth
  have hc := residual_control (b := b) W H hk s.positive hh s.length hM
    (by positivity : 0 ≤ 24*C) (smooth_remainder hv.smooth o) (hv.remainder_bound o (by positivity))
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Taylor
end
