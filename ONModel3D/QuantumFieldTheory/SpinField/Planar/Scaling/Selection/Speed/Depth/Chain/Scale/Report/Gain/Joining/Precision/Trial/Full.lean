module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Word

/-! Both the numerator and the denominator are integrated
against the same original field law. No conditional channel is
normalized at an interior vertex. -/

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

variable {B Ω : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [MeasurableSpace Ω] {m N : ℕ}
    {V : Finset Site} {T : Tilt (Word B m)} {s : ℝ}
    {P : Sensor Ω (Word B m)} {μ : ProbabilityMeasure Ω}

def row (P : Sensor Ω (Word B m)) (V : Finset Site)
    (T : Tilt (Word B m)) (s : ℝ) (K : Word B m → Law B) (ω : Ω) :=
  marked (inputs P V ω) (fun z => price T s z.val) (fun _ => K)

def read (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m)) (V : Finset Site)
    (T : Tilt (Word B m)) (s : ℝ) (K : Word B m → Law B) (g : (↥V → B) → ℝ) :=
  ∫ ω, ∑ z : ↥V → B, (∏ i, row P V T s K ω i (z i)) * g z ∂μ.toMeasure

omit [Nonempty B] in
theorem observe (hp : Positive T s) (hv : T.zone ⊆ V) (he : T.base = P.draw μ)
    (K : Word B m → Law B) (g : (↥V → B) → ℝ) :
    expect T.base (fun w => Translation.weight T s w *
      (Law.array fun i => K (V.restrict w i)).mean g) = read μ P V T s K g := by
  rw [integral hp hv he (fun x => (Law.array fun z => K (x z)).mean g)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact weighted_array (inputs P V ω) (fun z => price T s z.val) (fun _ => K) g

omit [Nonempty B] in
theorem denominator (hp : Positive T s) (hv : T.zone ⊆ V) (he : T.base = P.draw μ)
    (K : Word B m → Law B) :
    expect T.base (Translation.weight T s) = read μ P V T s K (fun _ => 1) := by
  simpa only [Law.mean_const,mul_one] using observe hp hv he K (fun _ => 1)

theorem read_pos (hp : Positive T s) (hv : T.zone ⊆ V) (he : T.base = P.draw μ)
    (K : Word B m → Law B) : 0 < read μ P V T s K (fun _ => 1) := by
  rw [← denominator hp hv he]
  exact hp.partition _

omit [Nonempty B] in
theorem ratio (hp : Positive T s) (hv : T.zone ⊆ V) (he : T.base = P.draw μ)
    (K : Word B m → Law B) (c : ℕ → Word B m → Law B) (i : ℕ)
    (g : Word B N → ℝ) (h : box (window m N i) ⊆ V) :
    chart T s K id c i g =
      read μ P V T s K (pull h (frozen c g i)) / read μ P V T s K (fun _ => 1) := by
  rw [chart,hp.mean,Translation.weighted,← denominator hp hv he,← observe hp hv he]
  refine congrArg (· / _) (congrArg (expect T.base) (funext fun w => ?_))
  rw [Pi.mul_apply,response_inside K h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
