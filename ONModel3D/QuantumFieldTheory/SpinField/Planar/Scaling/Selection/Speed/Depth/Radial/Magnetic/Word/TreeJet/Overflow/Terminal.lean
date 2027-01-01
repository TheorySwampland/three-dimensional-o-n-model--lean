module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Panel

/-! Control the bad probability on the entire joint output space using the selected leg and its own wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

open Critical Reference MeasureTheory NonGaussian Filter Real
open Stress.Fixed Stress.Fixed.Construction
open WallGate.Door (predict)
open Mesh.Root.Block (width width_pos center)
open Survey (Index span thickness shell referenceMass surface)
open Contact (Parcel)
open Selection.Observation.Estimate
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg)
open Equator.Rigid (axialUnit)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter
open Meet.Calibration (normalized)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m g j L k : ℕ} {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {w : List Signal.Mark} {α C M U D c : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "Z₀" => M*(C*3)*(2*(C*Magnet.rangeFactor m g))

open Meet.Mixing (mean)
open Survey (outcome observedAt panel)
open Stress.Fixed.Gap.Report (Test)

theorem terminal {V ζ : ℝ} (hcost : Cube.Cost ν V)
    (hK : Meet.Mixing.Interior K) (hr : Recovery.Letter.Restart.Repeated L P.read)
    (h : Magnet.Menu hν K P g j w U D c)
    (hb : 1 < width m) (hg : 8 ≤ g) (hh : 4 ≤ H₀)
    (hp : Parcel m g k j K w) (ha : Growth ν α C) (hc : Magnet.UniformCenter ν M) (hm : 0 < M)
    (hz : 0 < ζ) (i : Index w) :
    let T := panel K Y₀ (fun i a => ζ * Tag.mark i a) w
    let q := mean ((reader P).draw ν) T.sites
    (∑ a ∈ T.atoms, q (T.joint a) * (if Z₀ + 1 < |T.score q a i| then 1 else 0)) ≤
      (V*(U*exp (-c*j)))^2 := by
  intro T q
  let μ := outcome K Y₀ w (reader P) ν
  let F := fun i : Index w => surface P Tag.mark m g H₀ (w.get i)
  have hf : ∀ i, Test (F i) 1 := fun i =>
    Survey.surface_test P Tag.mark (fun i x => (Tag.abs_mark i x).le) m g H₀ (w.get i)
  have hv := Survey.surface_fibers (g := g) (H := H₀) P Tag.mark (fun i x => (Tag.abs_mark i x).le)
    w hν hK hr hz
  have hi := point_leg h hb hg hh hp ha hc hm
  obtain ⟨_,G,hG,hg'⟩ := hi i
  let X := fun _ : Index w => G
  let Y := fun i : Index w =>
    (√(R₀ i))⁻¹ • predict (span m g H₀ (w.get i) L) (Tag.average P (w.get i).2.2)
  let x := fun i : Index w => center 0 L (w.get i).1
  have hclear := Cube.clear hb (by omega : 0 < g) hh hp.gaps L
  refine panel_bound hv (fun j => (hi j).1) i (Survey.original_key Y₀ w (i := i))
    ((hf i).comp measurable_fst |>.integrable μ) (Z := Cube.shifted x X i ∘ Prod.fst)
    (.of_forall fun _ => hG _) ?_
  exact hcost.difference (F := Y) (G := X) (Survey.outcome_first K Y₀ w (reader P) ν)
    hclear i hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end
