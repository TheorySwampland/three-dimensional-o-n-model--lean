module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Interface
import Mathlib.Tactic.Linarith

/-! The low magnetic window remains available after changing the high cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

open Mark (Trace Linked panel gram)
open Mark.Group (coeff action)
open Joint.Change (weightedPanel kernelMatrix realArray)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period Letter.Period.Magnetic
open Slot (Room Placement Local)
open scoped Matrix

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)

open Slot

theorem window {q σ : ℝ} {w : Wide} (hσ : 0 < σ) (hs : Δ + 4*σ < 3/2)
    (he : low Q Δ (Δ+4*σ) = low Q Δ Δ) (hq : 1/3 ≤ q) (hq' : q < 1/2)
    (hw : w.val ≤ 1/10) :
    Room p.frame q w (p.frame.ratio.val^(Δ+2*σ)) ∧
      SpectralWindow p.result.table w Δ (p.frame.ratio.val^(Δ+2*σ)) := by
  let B := p.frame.ratio.val
  have hb : 1 < B := Gain.large p.frame
  have hb₀ := one_pos.trans hb
  have hl₁ : B^Δ < B^(Δ+2*σ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [hσ])
  have hl₂ : B^(Δ+2*σ) < B^(Δ+4*σ) :=
    Real.rpow_lt_rpow_of_exponent_lt hb (by linarith only [hσ])
  have hγ := Real.rpow_pos_of_pos hb₀ (Δ+2*σ)
  have hL : B^(Δ+2*σ) ≤ B^3 := by
    have h₃ := Real.rpow_le_rpow_of_exponent_le hb.le (show Δ+4*σ ≤ 3 by linarith only [hs])
    rw [Real.rpow_ofNat] at h₃
    exact hl₂.le.trans h₃
  have ht := radial_unit s hb (show 0 ≤ Δ+4*σ by linarith only [hσ,s.positive]) he hl₁ hl₂
  exact ⟨⟨p.result.valid.fit,hq',hq,hw,hγ,hL⟩,
    gauge w p.result.valid p.result.solution.steady,hl₁,
    denominator_unit w p.result.valid p.result.solution.steady p.result.control hγ.le hL ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template
end
