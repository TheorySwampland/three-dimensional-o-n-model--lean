module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Bit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Curve

/-! A positive-depth restart curve can use a constant entrance
law on the unmarked letters. Its entrance then reads only the
two colors of the single marking window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Critical MeasureTheory Reference
open Recovery.Letter
open Meet.Restart
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r : ℕ}

theorem curve_reader_eq (p : RealTest) (d : Spacing) (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R R' : Tag.Vector (Piece.Row q r) → Law A)
    (hR : ∀ a, Continuous (fun x => (R x).mass a))
    (hR' : ∀ a, Continuous (fun x => (R' x).mass a))
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    {k : ℕ} (hk : 0 < k) (s : ℝ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let U' := Vector.reader (Tag.tests ψ f) (Tag.channel e R' freq)
      (Tag.channel_continuous e R' freq hR')
    Seed.curve ν S p d U K k s = Seed.curve ν S p d U' K k s :=
  iterate_reader_eq ψ f R R' hR hR' e freq g m z t _ hk

theorem curve_constant_eq (p : RealTest) (d : Spacing) (ψ : RealTest) (f : Piece.Row q r → RealTest)
    (R : Tag.Vector (Piece.Row q r) → Law A) (hR : ∀ a, Continuous (fun x => (R x).mass a))
    (e : Tag.Gain) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ)
    {k : ℕ} (hk : 0 < k) (s : ℝ) :
    let K := Tagged.Omit.channel ψ f R e freq g m z t
    let U := Vector.reader (Tag.tests ψ f) (Tag.channel e R freq)
      (Tag.channel_continuous e R freq hR)
    let R₀ : Tag.Vector Empty → Law A := fun _ => R 0
    let U₀ := Vector.reader (Tag.tests ψ (fun _ : Empty => ψ)) (Tag.channel e R₀ freq)
      (Tag.channel_continuous e R₀ freq (fun a =>
        show Continuous (fun _ : Tag.Vector Empty => (R 0).mass a) from continuous_const))
    Seed.curve ν S p d U K k s = Seed.curve ν S p d U₀ K k s :=
  curve_reader_eq p d ψ f R (fun _ => R 0) hR (fun _ => continuous_const) e freq g m z t hk s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
