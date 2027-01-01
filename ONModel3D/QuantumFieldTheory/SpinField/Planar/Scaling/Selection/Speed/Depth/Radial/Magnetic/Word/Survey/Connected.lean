module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Localize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Placement

/-! One separation bound holds for all real local representatives
on all of the moving, admissible surveys. The private likelihoods
and the underlying spin law are fixed by the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

open MeasureTheory NonGaussian
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)

local notation "Spin" => SpinConfiguration 2
variable (P : Recovery.Letter.Sensor A 0 L) (a : Signal.Mark)

open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : ProbabilityMeasure Spin} {δ : ℝ} {k D : ℕ}
    {f : Index w → Spin → ℝ}

open Magnetic.Word.Contact (Parcel)

set_option maxHeartbeats 1100000 in
theorem connected (hν : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    ∃ η C c : ℝ, 0 < η ∧ 0 < C ∧ 0 < c ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [StandardBorelSpace A] [Nonempty A] {m L g j k : ℕ}
      {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (P : Recovery.Letter.Sensor A 0 L)
      {w : List Signal.Mark} {f : Index w → Spin → ℝ},
      1 < width m → 0 < g → Parcel m g k j K w → Repeated L P.read →
      (∀ i, Measurable (f i)) → (∀ i σ, |f i σ| ≤ 1) →
      let h := thickness 4 j
      let y := shell m g h
      LocalLegs m g h L w f →
      (∀ i : Index w, (iterate (rule hc) P (y (w.get i)).1).output.Small h (domain h) η) →
      Meet.Marker.Ring (outcome K y w (reader P) μ) (observedAt y w Prod.snd)
        (fun i => outsideInfo y w i f A) (fun i v => f i v.1) 1
        (2*(C * (1+(h:ℝ))^2 * Real.exp (-(c*((h:ℝ)-((h/2:ℕ):ℝ)))))) := by
  obtain ⟨η,C,c,hη,hC,hc',ha⟩ := ring_law μ hν ht
  refine ⟨η,C,c,hη,hC,hc',?_⟩
  intro A _ _ _ _ _ m L g j k K hc P w f hb hg hp hr hf hv h y hs hu
  exact ha (Nat.div_le_self h 2) hf hv (fun i a hi => hp.remote hc hb hg i a hi)
    (fun i => localize P hν hc hb hg hp.gaps hr hs i (hu i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
