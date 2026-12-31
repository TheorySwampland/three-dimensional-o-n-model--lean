module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Lookup

/-! Read all the sensors in a certified window of the actual lookup axis.
The same route is used through the entire window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory NonGaussian Reference Stress
open Carrier (Reported)
open Recovery.Layer.Band.Tree (grouped)
open Recovery.Layer.Match Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Tier (Route)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {ψ : RealTest} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q r n m L : ℕ} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d ξ t η κ z : ℝ} {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {b : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {ι : Type} {l : Filter ℕ} {F : Filter ι} {a K : ι → ℕ}


theorem accepted (hw : Carrier.Spin.Drive.Spans l F a K)
    (hb : b.kernel = Meet.Terminal.rule (Lookup.interior ψ f g m z D) 0)
    (ha : ∀ᶠ i in l, Chain.accepted ν g m z t L i)
    (hv : ∀ᶠ i in l, b.Valid
      (grouped (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L i) m) η)
    (hr : ∀ᶠ i in l, Reported ν (Lookup.letters hν S h ψ ξ g m z t D L i)
      (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L i) κ η) :
    let P := Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L
    let y := Lookup.letters hν S h ψ ξ g m z t D L
    ∀ᶠ u in F, ∀ i n : ℕ, i+n ≤ 3*K u+1 →
      ValidRun ν b κ η n (y (a u+i)) (P (a u+i)) := by
  intro P y
  refine visits (P := P) (p := y) hw hr ?_
  filter_upwards [ha,hv] with i hi hj
  refine ⟨?_,hj⟩
  rw [hb]
  have he : P (i+1) = (Recovery.Layer.Band.Tree.one (P i) m
      (Meet.Terminal.rule (Lookup.interior ψ f g m z D))).output := ite_eq_left hi
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
