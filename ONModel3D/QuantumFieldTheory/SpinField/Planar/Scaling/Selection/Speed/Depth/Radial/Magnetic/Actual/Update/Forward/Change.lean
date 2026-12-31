module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Forward.Mean
import Mathlib.Tactic.Abel

/-! Remove the output representative and the scalar produced by centering the increments in a single shift subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report (distance)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Route average Respects)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent)
open Actual.Update.Ring (Step Physical)
open Real (exp log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η ε κ : ℝ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A}

variable {q : Letters A} {hh : Homogeneous q} {hq : ∀ S x, 0 < entries q S x}
    {V H X Y Z : Hilbert q} {k : ℕ} {d D b B E R a : ℝ}

theorem replace_output (hk : 2 ≤ k) (hb : 0 < b)
    (h : ApproxShifts hh hq k d D E (V-X-Y))
    (hs : Couple.Shifts hh k b B (V-H))
    (ht : NormLE q k R (Z+a • (Hilbert.tests q).one-Y)) :
    ApproxShifts hh hq k (min d b) (D+2*B) (E+R) (H-X-Z) := by
  have hu : Couple.Shifts hh k b B (V-H-a • (Hilbert.tests q).one) := by
    obtain ⟨c,F,hF,hv⟩ := hs
    refine ⟨c-a,F,hF,?_⟩
    rw [hv,sub_smul]
    abel
  have hr : NormLE q k R (V-H+Z-Y-(V-H-a • (Hilbert.tests q).one)) := by
    convert ht using 1
    abel
  have hv := ApproxShifts.of_layers hq hk hb hu hr
  have hw := (h.mono (min_le_left d b) le_rfl le_rfl).sub
    (hv.mono (min_le_right d b) le_rfl le_rfl) (by omega)
  convert hw using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward
end
