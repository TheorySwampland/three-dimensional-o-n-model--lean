module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw.Cube

/-! The symmetry neighborhood for a stopping cube can be chosen before the direction, curve and frozen experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw

open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Critical Filter
open Calibration.High (table)
open Calibration.High.Interpret (Stamp)
open Joint.Change (exterior)
open Eliminate (low)
open Slot (atLevel ladder_entries)
open Experiment.Price (rotate)
open scoped Topology
variable {Q : FieldLaw 2} {Δ p p' d σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p'))
    (S : Calibration.High.Supply κ Q Δ p d u η)
local notation "Z" => Table.Map S.F.Tone

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Mobius.Table (Outside)
open Eliminate (Label)
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ p')] {a₀ b₀ C z : ℝ} {r₀ β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal p')}
    {y : OrthonormalBasis (Fin r₀) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a₀ b₀ →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a₀ b₀ C β n c₀ d₀ z)
    (hs : S.F.ends = t.book.ends)

open Reference
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Equator.Rigid (normalizedLaw)
open Acceleration.Euclidean (Program Inputs)
open Acceleration.Menu (Column Signal)
open scoped NNReal

variable {θ : Wide} {H C₁ δ T P D q : ℝ} {m j i b k a M n₁ : ℕ} {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {s : Signal A S.F u Δ σ} {h : Slot.Room S.F u θ (S.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z₁ : Column S s h hw r m j i b k C₁ T}
    {g : Acceleration.Cluster.Scheme S.F u r H δ m a}
    {hp : Acceleration.Cluster.Paid S.F η a m H ((S.F.ratio.val^(a+n₁))^(3-d)) q}
    {ρ : Group3 →* Equiv.Perm A}


include hs in
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5120 in
theorem mounted_cube (he : Equivariant sp S z₁ ρ) :
    ∀ᶠ x in 𝓝 S.base,
      ∀ {o : Program S.F r H δ η θ C₁} {curve : ℝ → Table.Map S.F.Tone}
        (Y : Draw.Local.Panel S z₁ g o hp curve M P D) (c : Inputs o) (v : ℝ),
        curve v = x → Y.Controlled v → Seed.Symmetric (o.path c v) →
        ∀ w : Stamp S.h S.m.a S.o (curve v), w.b = t.book →
        ∀ {K : Critical.Interaction.Kernel 2} {δ₁ : ℝ}, w.L = Grade.law K δ₁ →
          Spherical.Moment.Exchangeable K → Critical.Interaction.Conformal K δ₁ →
          Spherical.Moment.Signed K →
        ∀ (W : Reader A) (R : ℕ → ℕ) (mask : ℕ → ℕ → Bool),
          Experiment.Rectified Q W Δ ρ R (fun N => Y.trial
            ((groupedReader W Δ m).sensor.draw (normalizedLaw Q)) (box (R N)) c (mask N)) v := by
  filter_upwards [mounted sp e S t hs] with x hact o curve Y c v hx hv ho w hb K δ₁ hL hx' hc hK W R mask
  subst x
  have hT := Turn.transforms_lift sp e S t hs n₁
  exact Y.rectified he hT hv c ho ((hact w hb hL hx' hc hK).arc n₁) W R mask

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Raw
end
