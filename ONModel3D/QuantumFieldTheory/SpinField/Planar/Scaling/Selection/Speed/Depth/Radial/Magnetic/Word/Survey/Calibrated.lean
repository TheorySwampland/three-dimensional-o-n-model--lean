module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface

/-! Read the true calibrated wall representatives on the same
probability space as the physical sensor. The final bound is
uniform in all the markers and all the current words. -/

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
open Real Filter
open scoped Topology

set_option maxHeartbeats 1250000 in
theorem experiment (hν : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    (∀ᶠ j : ℕ in atTop, variationCost C c j ≤ exp (-2 * (j:ℝ)^3)) ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [StandardBorelSpace A] [Nonempty A] {m L g j k : ℕ}
      {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (P : Recovery.Letter.Sensor A 0 L) {w : List Signal.Mark},
      1 < width m → 0 < g → Parcel m g k j K w → Repeated L P.read →
      ∀ (d : Fin 2 → A → ℝ), (∀ i x, |d i x| ≤ 1) →
      let h := thickness 4 j
      let y := shell m g h
      let T := outcome K y w (reader P) μ
      let f := fun i : Index w => surface P d m g h (w.get i)
      4 ≤ h →
      (∀ i : Index w, (iterate (rule hc) P (y (w.get i)).1).output.Small h (domain h) η) →
      Meet.Marker.Ring T (observedAt y w Prod.snd) (fun i => outsideInfo y w i f A)
        (fun i v => f i v.1) 1 (variationCost C c j) ∧
      ∀ b > (0:ℝ), Fibers K y (fun i a => b*d i a) w ((reader P).draw μ)
        T Prod.snd (fun i v => f i v.1)
        (referenceMass (K := K) (g := g) (H := h) d w ((reader P).draw μ)) b := by
  obtain ⟨η,C,c,hη,hC,hc,h⟩ := connected hν ht
  refine ⟨η,hη,C,hC,c,hc,cubic hC hc,?_⟩
  intro A _ _ _ _ _ m L g j k K hc P w hb hg hp hr d hd H' y T f hh hs
  have hf (i : Index w) := surface_test P d hd m g H' (w.get i)
  exact ⟨h hc P hb hg hp hr (fun i => (hf i).1) (fun i => (hf i).2)
    (surface_local P d hd m g hh w) hs,
      fun b hb' => surface_fibers P d hd w hν hc hr hb'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
