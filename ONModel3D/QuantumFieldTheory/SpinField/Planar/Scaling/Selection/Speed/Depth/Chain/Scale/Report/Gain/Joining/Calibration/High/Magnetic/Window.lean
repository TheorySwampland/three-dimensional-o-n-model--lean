module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Probe
import Mathlib.Tactic.Linarith

/-! Reuse the marked table at the first magnetic gap. The rate in
the table variable is obtained by dividing the desired radius by
the compensation per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Equator.Rigid (normalizedKernel)
open scoped Ring

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)

def discount (σ : ℝ) := X.F.ratio.val^(Δ+2*σ) / X.m.a

theorem discount_pos (σ : ℝ) : 0 < X.discount σ :=
  div_pos (Real.rpow_pos_of_pos X.F.ratio.property _) X.m.positive

theorem restore (σ : ℝ) :
    X.m.a * X.discount σ = X.F.ratio.val^(Δ+2*σ) :=
  mul_div_cancel₀ _ X.m.positive.ne'

theorem magnetic (h : Δ+2*σ ≤ d) : Room X.F u η (X.discount σ) := {
  fit := X.h.fit
  lower := X.h.lower
  upper := X.h.upper
  width := X.h.width
  radius := X.discount_pos σ
  small := by
    apply le_of_mul_le_mul_left _ X.m.positive
    rw [X.restore,X.radius]
    exact Real.rpow_le_rpow_of_exponent_le X.large.le h
}

structure Gap (σ : ℝ) (Q : FieldLaw 2) (Δ d : ℝ) : Prop where
  positive : 0 < σ
  room : Δ+2*σ ≤ d
  spectrum : low Q Δ (Δ+4*σ) = low Q Δ Δ

theorem magnetic_unit (s : Spectrum Q Δ) (h : Gap σ Q Δ d) :
    IsUnit (denominator X.F (X.discount σ) X.m.v) := by
  have hb := (X.magnetic h.room).small
  have hl : X.m.a * X.discount σ ≤ X.m.L :=
    (mul_le_mul_of_nonneg_left hb X.m.positive.le).trans X.m.radius
  refine High.unit X.F (X.discount_pos σ) hb X.m.positive hl X.m.v X.m.direct X.m.ladder
    X.m.control ?_
  rw [X.restore,X.dilation]
  exact radial_unit s X.large (by linarith only [s.positive,h.positive] : 0 ≤ Δ+4*σ)
    h.spectrum (Real.rpow_lt_rpow_of_exponent_lt X.large (by linarith only [h.positive]))
    (Real.rpow_lt_rpow_of_exponent_lt X.large (by linarith only [h.positive]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
