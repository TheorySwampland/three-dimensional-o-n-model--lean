module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Atlas
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cone

/-! Use one symmetry neighborhood on all bounded stationary directions before choosing the stopping depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Network Network.Flow Filter Critical
open Network.Eliminate (low Label)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology Ring

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η θ : Wide} {X : Calibration.High.Supply κ Q Δ p d u η}
    (hs : X.F.ends = t.book.ends)

open Joint.Change (dual pairing)
open Critical.Interaction (OrthogonalLaw Kernel)
open Experiment.Price (rotate)
local notation "Z" => Table.Map t.frame.Tone
local notation "o" => t.result.table
local notation "P₀" => t.frame.slice t.gain.sheet η.width
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open Acceleration
open Grade.Fixed (spread)
open Reference Recovery.Letter
open scoped NNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] {ρ : Group3 →* Equiv.Perm A}
    {σ r₂ H δ C T q₀ D P₁ B₀ : ℝ} {m j i k n a M b₁ : ℕ}

open Equator.Rigid (normalizedLaw)
open Experiment.Reading (groupedReader)
variable [MeasurableSingletonClass A]


open Translation

variable {V B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (direction : V → B) (hv : ∀ v, ‖direction v‖ ≤ 1)
    (hw : η.val < θ.val) {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {curve : B → Table.Map X.F.Tone} (hx : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0)
    {s : Acceleration.Menu.Signal A X.F u Δ σ}
    (z : Acceleration.Menu.Column X s h hw.le r₂ m j i b₁ k C T)
    (g : Acceleration.Cluster.Scheme X.F u r₂ H δ m a)
    (hp : Acceleration.Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q₀)
    (he : Equivariant sp X z ρ)
    {I : V → Precision.Seed.Bare.Rooted X.F (r₂*(1/2+δ)) r₂ H η θ B₀}
    (hI : ∀ v, Seed.Invariant (I v)) (L₀ : ℝ)
variable (Y : ∀ v, Local.Panel X z g
    (Euclidean.constant ((I v).system C L₀ g.geometry.positive.le)) hp
    (fun τ : ℝ => curve (τ • direction v)) M P₁ D)

include hs hv hx ha he hI in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem uniform_cubes (hc : ∀ᶠ b in 𝓝 (0:ℝ), ∀ v, (Y v).Controlled b) :
    ∀ᶠ b in 𝓝 (0:ℝ), ∀ v, ∀ {x : Table.Map t.frame.Tone} {K : Kernel 2} {δ₁ : ℝ},
      Spherical.Moment.Signed K →
      Calibration.Parent.Seed.Orbit.Token t X (curve (b • direction v)) x K δ₁ →
      ∀ (W : Reader A) (D₀ : ℕ),
        Experiment.Rectified Q W Δ ρ (fun N => Experiment.reach m (D₀*N) 1)
          (fun N => (Y v).trial ((groupedReader W Δ m).sensor.draw (normalizedLaw Q))
            (box (Experiment.reach m (D₀*N) 1)) () (stop (D₀*N))) b := by
  have ht : Tendsto curve (𝓝 0) (𝓝 X.base) := by rw [← hx]; exact ha.continuousAt.tendsto
  have hr := ht.eventually (Turn.Raw.mounted_cube sp e X t hs
    (g := g) (hp := hp) (M := M) (P := P₁) (D := D) he)
  filter_upwards [hc,Calibration.Parent.Seed.Axis.carry hv hr] with b hctl hm v x K δ₁ hK w W D₀
  exact hm v (Y v) () b rfl (hctl v) ((hI v).system C L₀ g.geometry.positive.le)
    w.stamp w.book w.kernel w.exchangeable w.conformal hK W
    (fun N => Experiment.reach m (D₀*N) 1) (fun N => stop (D₀*N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
