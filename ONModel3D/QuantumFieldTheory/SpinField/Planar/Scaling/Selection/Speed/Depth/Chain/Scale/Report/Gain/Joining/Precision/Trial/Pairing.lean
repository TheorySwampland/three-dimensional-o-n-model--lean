module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Replace

/-! A joint test of the microscopic graph rows is the
weighted expectation before normalization. The test can include
all the exterior factors and need not be a probability. -/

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

def valuation (g : (↥V → B) → ℝ) :=
  ∑ a, O (fun i => G i (a i)) * g a

variable (hp : Positive T s)
    (hr : represents O K q (fun i => price T s i.val) G)
    (hq : ∀ x : ↥V → Word B m, O (fun i => q i (x i)) = exposed T s V x)

include hp hr hq

theorem valuation_eq (g : (↥V → B) → ℝ) :
    valuation O G g = expect T.base (fun w => Translation.weight T s w *
      (Law.array fun i => K (V.restrict w i)).mean g) := by
  rw [expose hp (fun x => (Law.array fun i => K (x i)).mean g),
    valuation,paired_value O K q _ G hr]
  refine sum_congr rfl fun x _ => ?_
  rw [hq,product]

theorem valuation_one :
    valuation O G (fun _ => 1) = expect T.base (Translation.weight T s) := by
  rw [valuation_eq O K q G hp hr hq]
  simp only [Law.mean_const,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
