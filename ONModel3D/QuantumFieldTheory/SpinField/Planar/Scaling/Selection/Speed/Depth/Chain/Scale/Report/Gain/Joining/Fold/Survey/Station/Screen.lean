module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Exchange

/-! Obtain screening of every long-scale private measurement along a family of laws with a common shielding estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Reference Critical Finset Real Filter
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Letter (Word)
open Radial.Magnetic.Word.Cluster (Cell)
open Radial.Magnetic.Word.Track (Screened Room RealStep Sides report)
open Radial.Magnetic.Word.Probe (size)
open Radial.Magnetic.Word.Collar (base base_pow)
open Carrier.Tier (Route)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {B j M b m n h : ℕ} {c D : ℝ}

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : ℕ → Letters A} {l : Filter ℕ} {u : ℕ → ℕ}
    {r : Route A (Word A m)}

theorem screened (hK : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hK 0)
    (hc : 0 < c) (hD : 0 ≤ D)
    (hq : ∀ᶠ s in l, Trace.Strict (q s) ∧ Trace.Shielded r (q s) c D)
    (hu : Tendsto u l atTop) :
    Screened K l u (fun s _ => q s) := by
  intro M B _
  filter_upwards [hq,hu.eventually (cheap hD hc r.length M B),hu.eventually_ge_atTop 4,
    hu.eventually_ge_atTop (2*r.length)] with s hs hb h₁ h₂ i _ a h S hw ha I J _ _ F G hfg
  have hn : 16 ≤ u s^2 := Nat.pow_le_pow_left h₁ 2
  have hd : 2*(r.length*u s^2) ≤ h := by
    rw [← mul_assoc]
    refine (Nat.mul_le_mul_right _ h₂).trans ?_
    rw [← pow_succ']
    exact hw.1
  have he := mixing hK hr hD hs.1 hs.2 hn hd hw ha F G hfg
  exact fun T hT f hf => (he T hT f hf).trans (mul_le_mul_of_nonneg_left hb hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
