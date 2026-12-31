module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Lookup

/-! Read the selected profiles from the actual masked lookup trajectory,
including the precise law at the restart level. -/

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


theorem profiles [F.NeBot] (hw : Carrier.Spin.Drive.Spans l F a K)
    (hb : b.kernel = Meet.Terminal.rule (Lookup.interior ψ f g m z D) 0)
    (ha : ∀ᶠ i in l, Chain.accepted ν g m z t L i)
    (hv : ∀ᶠ i in l, b.Valid
      (grouped (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L i) m) η)
    (hr : ∀ᶠ i in l, Reported ν (Lookup.letters hν S h ψ ξ g m z t D L i)
      (Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L i) κ η)
    (hK : Tendsto K F atTop) (c k n : ι → ℕ) (hk : ∀ u, k u < n u)
    (hn : ∀ᶠ u in F, c u+n u ≤ 3*K u+1) :
    let P := Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) ξ g m z D L
    let y := Lookup.letters hν S h ψ ξ g m z t D L
    ∃ x : ∀ u, Profile ν b κ η (k u),
      (∀ u, ∃ i, Profile.Aligned y P (x u) i (n u)) ∧
      ∀ᶠ u in F, Profile.Aligned y P (x u) (a u+c u) (n u) := by
  intro P y
  refine Profile.select (P := P) (p := y) hw hK hr ?_ c k n hk hn
  filter_upwards [ha,hv] with i hi hj
  refine ⟨?_,hj⟩
  rw [hb]
  have he : P (i+1) = (Recovery.Layer.Band.Tree.one (P i) m
      (Meet.Terminal.rule (Lookup.interior ψ f g m z D))).output := ite_eq_left hi
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
