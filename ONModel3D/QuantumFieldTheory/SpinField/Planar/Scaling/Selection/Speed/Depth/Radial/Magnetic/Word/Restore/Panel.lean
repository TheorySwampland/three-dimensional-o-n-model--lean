module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Fibers

/-! Assemble the calibrated point sequence, true reference pairs and measured ring powers before taking the magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology
open Meet.Mixing (mean)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype κ] [DecidableEq κ]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}

omit [Fintype κ] [DecidableEq κ] in
set_option maxHeartbeats 1200000 in
theorem Calibrated.panel (h : Calibrated μ W k δ m g K b ε B C L c ρ F)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hK : Meet.Mixing.Interior K) (ht : Meet.Restart.Tight W) (hb : 1 < width m)
    (hg : 0 < g) (hs : 0 < d) (hM : Product.Markov μ)
    (t : F.Tone) (hj : Meet.Weight.start C (F.size t) ≤ j)
    (w : Contact.Words t) (hw : Geometry.Ready ε t j w)
    (hp : Contact.Parcel m g 0 j K (marks b t j w)) (hr : Paid j ρ c)
    (ha : thickness 4 j ≤ span m j →
      Wall hK μ W (thickness 4 j) (span m j) (Real.exp (-2*(j:ℝ)^3))) :
    let T := Survey.panel K (shell m g (thickness 4 j)) (fun i x => d * Tag.mark i x)
      (marks b t j w)
    T.Positive (mean (W.sensor.draw μ) T.sites) ∧
      T.Restores (mean (W.sensor.draw μ) T.sites) (stationaryPoint k δ b t w) j B L c := by
  obtain ⟨q,hq,hu,hv,hsub,hfine⟩ := h t j hj w hw
  have h₁ := fibers (μ := μ) hK ht hb hg hr.1 hp hM hs
  have h₂ := measured hK ht hb hg hr.1 hp (Real.exp_pos _).le ha
  intro T
  refine closure hq ?_
  filter_upwards [hfine] with n hn
  exact joint (Survey.outcome_first K _ _ W.sensor μ) h₁ hu hv hρ h₂ hB hL hc.le hp.count
    hr.2.1 hr.rate hr.2.2 hn.1 hsub hn.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
