module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! Evaluate an arbitrary finite first-row observable inside
the same continuum word integral as the complete tilt. -/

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

def price (T : Tilt (Word B m)) (s : ℝ) (z : Site) (w : Word B m) :=
  (1 + T.u z w s).re

def product (T : Tilt (Word B m)) (s : ℝ) (V : Finset Site) (x : ↥V → Word B m) :=
  ∏ z, price T s z.val (x z)

omit [Fintype B] [Nonempty B] [MeasurableSingletonClass B] in
theorem weight_eq (hp : Positive T s) (hv : T.zone ⊆ V) (w : Site → Word B m) :
    Translation.weight T s w = product T s V (V.restrict w) := by
  rw [Translation.weight,hp.product,Complex.ofReal_re,product]
  refine Eq.trans ?_ (prod_attach V (fun z => price T s z (w z))).symm
  exact prod_subset hv fun z _ hz => by simp [T.off z hz]

def inputs (P : Sensor Ω (Word B m)) (V : Finset Site) (ω : Ω) (z : ↥V) :=
  P.read ω z.val

omit [Nonempty B] in
theorem integral (hp : Positive T s) (hv : T.zone ⊆ V) (he : T.base = P.draw μ)
    (f : (↥V → Word B m) → ℝ) :
    expect T.base (fun w => Translation.weight T s w * f (V.restrict w)) =
      ∫ ω, (Law.array (inputs P V ω)).mean
        (fun x => product T s V x * f x) ∂μ.toMeasure := by
  have hs (w) : Translation.weight T s w * f (V.restrict w) =
      (fun x => product T s V x * f x) (V.restrict w) := by rw [weight_eq hp hv]
  rw [he,expect_word (F := fun x => product T s V x * f x) hs,← Meet.Mixing.Private.integral]
  rfl

def pull (h : box N ⊆ V) (g : Word B N → ℝ) (x : ↥V → B) :=
  g (fun i => x ⟨i.val,h i.property⟩)

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem response_full (K : Word B m → Law B) (h : box N ⊆ V)
    (g : Word B N → ℝ) (x : ↥V → Word B m) :
    (Law.array (fun z => K (x z))).mean (pull h g) =
      (Law.array (fun i : ↥(box N) => K (x ⟨i.val,h i.property⟩))).mean g := by
  let e : ↥(box N) ↪ ↥V :=
    ⟨fun i => ⟨i.val,h i.property⟩,
      fun _ _ he => Subtype.ext (congrArg (fun z : ↥V => z.val) he)⟩
  exact (restrict_array (fun z => K (x z)) e).mean g

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem response_inside (K : Word B m → Law B) (h : box N ⊆ V)
    (g : Word B N → ℝ) (y : Site → Word B m) :
    response K id g y = (Law.array (fun z => K (V.restrict y z))).mean (pull h g) := by
  rw [response_full]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart
end
