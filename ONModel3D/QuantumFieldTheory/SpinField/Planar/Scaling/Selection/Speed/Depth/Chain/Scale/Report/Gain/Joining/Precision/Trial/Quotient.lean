module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pairing

/-! Recover the frozen test in the measured chart with
the original positive partition, without any normalization at
an interior site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart

open Filter Reference MeasureTheory
open Finset hiding expect
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive weight)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m N : ℕ}
    {V : Finset Site} {T : Tilt (Word B m)} {s : ℝ}

variable {E : ↥V → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (O : ContinuousMultilinearMap ℝ E ℝ)
    (K : Word B m → Law B)
    (q : ∀ i, Word B m → E i) (G : ∀ i, B → E i)

variable (hp : Positive T s)
    (hr : represents O K q (fun i => price T s i.val) G)
    (hq : ∀ x : ↥V → Word B m, O (fun i => q i (x i)) = exposed T s V x)

include hp hr hq

theorem valuation_pos : 0 < valuation O G (fun _ => 1) := by
  rw [valuation_one O K q G hp hr hq]
  exact hp.partition _

theorem valuation_ratio (c : ℕ → Word B m → Law B) (i : ℕ)
    (g : Word B N → ℝ) (h : box (window m N i) ⊆ V) :
    chart T s K id c i g =
      valuation O G (pull h (frozen c g i)) / valuation O G (fun _ => 1) := by
  rw [valuation_one O K q G hp hr hq,valuation_eq O K q G hp hr hq,
    chart,hp.mean,Translation.weighted]
  refine congrArg (· / _) (congrArg (expect T.base) (funext fun w => ?_))
  rw [Pi.mul_apply,response_inside K h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
