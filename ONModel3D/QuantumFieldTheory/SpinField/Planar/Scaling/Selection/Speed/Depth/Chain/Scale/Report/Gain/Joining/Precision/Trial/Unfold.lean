module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Prior

/-! Expand each exterior factor using its own actual sensor law.
The factor may vary with the position and need not be Euclidean. -/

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

def external (P : Sensor Ω (Word B m)) (T : Tilt (Word B m)) (s : ℝ)
    (V : Finset Site) (ω : Ω) :=
  ∏ z ∈ T.zone \ V, (P.read ω z).mean (price T s z)

omit [Nonempty B] in
theorem outside_value (P : Sensor Ω (Word B m)) (T : Tilt (Word B m)) (s : ℝ)
    (V : Finset Site) (ω : Ω) :
    Joining.value P (outside T s V) ω = external P T s V ω := by
  let U := T.zone \ V
  let g := fun (z : ↥U) => price T s z.val
  have hh (w : Site → Word B m) : outside T s V w =
      (fun x : ↥U → Word B m => ∏ z, g z (x z)) (U.restrict w) :=
    (prod_attach U (fun z => price T s z (w z))).symm
  rw [value_word P (F := fun x : ↥U → Word B m => ∏ z, g z (x z)) hh]
  change (Law.array (fun z : ↥U => P.read ω z.val)).mean (fun x => ∏ z, g z (x z)) = _
  rw [Law.array_factor]
  exact prod_attach U (fun z => (P.read ω z).mean (price T s z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
