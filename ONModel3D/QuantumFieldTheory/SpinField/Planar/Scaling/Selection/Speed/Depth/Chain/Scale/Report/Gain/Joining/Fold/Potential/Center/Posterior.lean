module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Exponential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction

/-! The finite posterior and every positive mixed direction are unchanged after centering an insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon energy)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord)
open Actual.Update (posterior)
open Actual.Update.Dual (reading)
open Actual.Update.Power (Pair update extract)
open Actual.Reverse (Test Row)
open Actual.Jet (point)
open Recovery.Layer.Band.Tree (combine)

variable {A : Type} {m s n k d : ℕ} {κ : ℝ} {H V W : Layers A}

set_option maxHeartbeats 700000


variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

namespace Offset

theorem predict (h : Offset V W) (s d : ℕ) (f : Test A s) :
    posterior hc hq s d V f = posterior hc hq s d W f := by
  obtain ⟨a,ha⟩ := h.extensive (combine s m)
  funext y
  rw [Update.posterior_coeff,Update.posterior_coeff,funext ha,response_shift]

theorem read (h : Offset V W) (d : ℕ) (F : Row A s) :
    reading hc hq d V F = reading hc hq d W F := by
  apply LinearMap.ext
  intro f
  rw [Update.Dual.reading_apply,Update.Dual.reading_apply,h.predict hc hq]

theorem row (h : Offset V W) (d : ℕ) (F : Row A s) :
    (update hc hq hz s d (V,F)).2 = (update hc hq hz s d (W,F)).2 := by
  simp only [update,h.read hc hq]

theorem insert (h : Offset V W) (H : Layers A) (s d : ℕ) :
    mixed hc hq s (d+1) H V = mixed hc hq s (d+1) H W := by
  obtain ⟨a,ha⟩ := h.block m s
  have he : vary hc hq s (d+1) (fun _ => H) 1 = 0 :=
    Meet.Coefficient.cancel _ _ _ _
  rw [mixed,mixed,ha,map_add,map_smul,he,smul_zero,add_zero]

theorem push (h : Offset V W) (H : Layers A) (d : ℕ) :
    forward hc hq z (d+1) H V = forward hc hq z (d+1) H W := by
  simp only [forward,increment,h.insert hc hq]

theorem directed (h : Offset V W) (H : Pair A s) (F : Row A s) (d : ℕ) :
    direction hc hq hz s (d+1) (H,(V,F)) = direction hc hq hz s (d+1) (H,(W,F)) := by
  apply Prod.ext
  · exact h.push hc hq _ _
  simp only [direction]
  refine congrArg (extract (E := Row A s) (d+1+1) 1) (funext fun t => ?_)
  exact ((h.scaled t).add H.1).row hc hq hz (d+1) (H.2 + t • F)

end Offset

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
