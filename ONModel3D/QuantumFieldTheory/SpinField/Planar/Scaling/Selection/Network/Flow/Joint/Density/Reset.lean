module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Calibration

/-! Changing only the two real normalization rows keeps the period equation, column and every other scale unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Critical
open Stress.Fusion.Odd
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Mobius.Table (Kit)
open scoped Classical

variable {Q : FieldLaw 2} {Δ : ℝ} {κ τ : Type} [Fintype κ]
    {F : Frame κ} {N : Tuning κ} {k : Kit κ}
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {o : F.Tables} {r : ℕ} (s : Spectrum Q Δ)
    (hr : Realization F N (normalizedKernel Q) Δ k f g D)
    (hc : Control (radial (normalizedKernel Q) Δ F.ratio.val) f g D (F.ratio.val^3))
    (b : F.Solvable τ N r o (reference (normalizedKernel Q) Δ k F.protect F.ratio.val))

def reset : F.Solvable τ {N with normal := normal g} r o
    (reference (normalizedKernel Q) Δ k F.protect F.ratio.val) := by
  refine ⟨b.steady,b.pairing,b.fold,b.spread,b.equation,b.long,b.long',b.fine,b.fine',
    b.apart,b.soft,?_,b.empty⟩
  have hB := one_lt_pow₀ F.period_gt F.long_pos
  obtain ⟨e,_,he,hp,_⟩ := s.point_channel hB hc (F.pointFactor_pos N Δ)
  exact (reset_valid hr).point hc.inverse b.steady b.pairing he hp
    (separates he hp) b.long b.long'

def resetData (d : b.PeriodData) : (reset s hr hc b).PeriodData :=
  ⟨d.column,d.project,d.normalized,d.base,d.system,d.rhs,d.last⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
