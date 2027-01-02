module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Fibers

/-! Recover one calibrated stationary word. The prediction's full second moment retains the geometric factor, whereas the error in its mean does not. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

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
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Trace (Strict Shielded Fixed)
open Joining.Passage (Annular)
open Joining.Noise (fine)
open Joining.Division (Restores Moments)
open Letter.Packet.Field (Realizes)
open Carrier.Tier (Route)
open Meet.Mixing (mean)
open Real

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A]
    {m g j : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {μ : FieldLaw 2} {W : Reader (A × Tag.Bits)} {k : Critical.Interaction.Kernel 2}
    {δ ε B C L c ρ d : ℝ} {F : Frame κ} {b : Book κ}
    {r : Route (A × Tag.Bits) (Word (A × Tag.Bits) m)}
    {e D v b₀ a : ℝ} {p : Letters (A × Tag.Bits)}

omit [Nonempty A] in
set_option maxHeartbeats 1300000 in
theorem recover (h : Priced μ W k δ m g K b ε B C L c ρ F)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c) (hρ : 0 ≤ ρ)
    (hK : Meet.Mixing.Interior K) (ht : Meet.Restart.Tight W) (hb : 1 < width m)
    (hg : 0 < g) (hs : 0 < d) (hM : Product.Markov μ)
    (t : F.Tone) (hj : Meet.Weight.start C (F.size t) ≤ j)
    (w : Contact.Words t) (hw : Geometry.Ready ε t j w)
    (hp : Contact.Parcel m g 0 j K (marks b t j w)) (hr : Paid j ρ (c/2))
    (hcharge : L*exp (-c*(j:ℝ)) * exp (B*F.size t) ≤ L*exp (-(c/2)*(j:ℝ)))
    (ha : thickness 4 j ≤ span m j →
      Wall hK μ W (thickness 4 j) (span m j) (exp (-2*(j:ℝ)^3))) :
    let T := Survey.panel K (shell m g (thickness 4 j)) (fun i x => d * Tag.mark i x)
      (marks b t j w)
    let P := mean (W.sensor.draw μ) T.sites
    T.Positive P ∧ T.Priced P (stationaryPoint k δ b t w) j B L (c/2) (exp (B*F.size t)) := by
  obtain ⟨q,hq,hu,hv,hsub,hfine⟩ := h t j hj w hw
  have h₁ := Restore.fibers (μ := μ) hK ht hb hg hr.1 hp hM hs
  have h₂ := measured hK ht hb hg hr.1 hp (exp_pos _).le ha
  have hE := one_le_exp_iff.mpr (mul_nonneg (zero_le_one.trans hB) (F.size_nonneg t))
  intro T P
  refine Profile.Panel.Priced.limit hq ?_
  filter_upwards [hfine] with n hn
  exact joint (Survey.outcome_first K _ _ W.sensor μ) h₁ hu hv hρ h₂ hB hE hL
    (half_pos hc).le hp.count hr.2.1 hr.rate hr.2.2 (mul_nonneg hL (exp_pos _).le)
    hcharge hn.1 hsub hn.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
