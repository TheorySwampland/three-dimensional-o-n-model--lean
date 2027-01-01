module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seeded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed.Paid

/-! Keep the two singleton copies on the same unmarked trajectory.
The companion copy uses the radial replacement at the sampled parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Slot (Mass)
open High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Euclidean (Program Inputs)
open Precision.Seed.Bare (Rooted)
open Turn.Draw.Local (Panel)

variable {κ : Type} {F : Frame κ} {η θ : Wide} {u r q : ℝ}

theorem paired_background {x : Bundle.Activity F u r}
    {T : Mass F u →L[ℝ] Mass F u} (hx : x ∈ Turn.activities F u r (q^2) η)
    (ht : ∀ v, Turn.Fixed η v → Turn.Fixed η (T v)) :
    Affine.Background η q (Bundle.duplicate F u r T x) := by
  rw [Bundle.duplicate_apply]
  exact Affine.background hx
    ⟨Bundle.flat_repeat id T _ (Bundle.homogeneous_project x hx.1),
      fun i => ht _ (hx.2.project hx.1 i)⟩

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (sp : Spectrum Q Δ) {X : Supply κ Q Δ p d u η}
    {M a n m j i b k : ℕ} {H δ C σ T P D B L t : ℝ}
    {A : Type} [Fintype A] {s : Signal A X.F u Δ σ}
    {h : Slot.Room X.F u θ (X.F.ratio.val^3)} {hw : η.val ≤ θ.val}
    {z : Column X s h hw r m j i b k C T}
    {g : Cluster.Scheme X.F u r H δ m a}
    {hp : Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q}
    {o : Program X.F r H δ η θ C} {curve : ℝ → Table.Map X.F.Tone}
    (Y : Panel X z g o hp curve M P D)
    {I : Rooted X.F (r*(1/2+δ)) r H η θ B}

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 900000 in
theorem panel_sector (ht : Y.Controlled t) (i₀ : Inputs o)
    (hs : Turn.PairedSource sp X z) (hI : Turn.Seed.Invariant I)
    (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (hc : ∀ v, Turn.Fixed η v → Turn.Fixed η (X.arc n (curve t) v)) :
    Y.vector full t (i₀,none) ∈ Turn.inputs sp p ∧ ∀ l,
      Affine.Background η q
        (Bundle.duplicate X.F u r (X.arc n (curve t)) (Y.array full t (i₀,none) l)) := by
  have hseed : ∀ v, v ∈ Turn.inputs sp p →
      Turn.Draw.Local.localSeed X z g o hp.one (i₀,none) t v ∈ Turn.activities X.F u r (q^2) η := by
    intro v hv
    rw [Turn.Draw.Local.seed_none]
    exact Turn.seeded sp X z g (o.path i₀ t) hs
      (hi.symm ▸ I.system_covariant C L g.geometry.positive.le)
      (hi.symm ▸ hI.system C L g.geometry.positive.le) hp.one t v hv
  have hstep : ∀ x, x ∈ Turn.activities X.F u r (q^2) η →
      Turn.Draw.advance X g hp curve t x ∈ Turn.activities X.F u r (q^2) η :=
    fun x hx => ⟨Turn.Draw.advance_homogeneous X g hp curve t x hx.1,
      Turn.Draw.advance_balanced X g hp curve t x hx.1 hx.2 hc⟩
  have hv := Y.branch.coordinate_sector ht.1 (Y.sector sp) (Turn.activities_closed _ _ _ _ _)
    (Turn.inputs_closed sp p) (i₀,none) hseed hstep full
  exact ⟨hv.1,fun l => paired_background (hv.2 l) hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
