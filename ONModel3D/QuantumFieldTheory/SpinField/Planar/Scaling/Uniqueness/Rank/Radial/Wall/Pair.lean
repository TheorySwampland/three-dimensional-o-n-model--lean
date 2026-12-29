module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Scale

/-! The actual exterior prediction of a small dipole is a shared
magnetic observation. Its pairing with any second interior dipole is
exactly the quarter-sphere reflected pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation (Point)
open NonGaussian (betaChi)
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Layer.Match.Sphere (Row)
open scoped InnerProductSpace Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ b r : ℝ}

open Planar.Recovery.Layer.Match.Sphere (Positive)
open Collision (HasProducts)

variable {X Y : Pulse} {hQ : HasProducts Q} {c : ℝ}

theorem value_row (X : Pulse) (hQ : HasProducts Q) : RealizesRow (pulse X) (X.value hQ) := by
  unfold RealizesRow
  simpa only [funext (pulse_apply X)] using X.value_ae hQ

theorem exterior_prediction {v : Magnetic Q} (hv : Germ 1 v) :
    AEStronglyMeasurable[info exterior] v Q.toMeasure :=
  (mem_lpMeas_iff_aestronglyMeasurable.mp (Collar.mem.mpr hv)).mono
    (info_mono (fun _ hx => hx.1 : shell 1 ⊆ exterior))

theorem prediction_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
    (hp : Positive Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hX : X.supported b) (ha : X.pair.Admissible) (hb : 0 < b) (hb' : b < 1/8)
    (hY : Y.supported c) (ha' : Y.pair.Admissible) (hd : 0 < c) (hd' : c < 1/8)
    (hQ : HasProducts Q) :
    ⟪Outer.predict (1/4) (X.value hQ),Outer.predict (1/4) (Y.value hQ)⟫_ℝ =
      Row.pair Q (pulse X) (mirror Δ (pulse Y)) := by
  have hxi := (pulse_supported hX ha hb hb').2
  have hyi := (pulse_supported hY ha' hd hd').1
  have hxy := value_row X hQ
  have hyy := value_row Y hQ
  have hv := Collar.pulse hν hS hf h hs (hQ := hQ) hX hb'
  have hi := interior_prediction hν hS hf h (hxy.measurable hxi) hv
    (fun _ hB => Outer.near hs hB)
  obtain ⟨y,hy⟩ := row_vector (mirror_square hc (interior_good hyi) hyy.square)
  have he := fixed hp hc hi (exterior_prediction hv) (interior_good hyi) hyy hy
  have hm := region_mem (r := 1/4) (fun _ h => h) (hy.measurable (mirrored_out hyi Δ))
  rw [real_inner_comm,Outer.inner (Outer.predict_mem _ _),real_inner_comm,← he,
    Outer.inner hm,hxy.inner hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall
end
