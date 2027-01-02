module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Initial.Moment.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel

/-! At a real stationary point, the same stamped sheet gives the ordinary moments and the magnetic exponent of the surveyed kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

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
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {g : τ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l₀ : Filter I} {w : I → Fin r → ℝ}
    {P₀ : I → FieldLaw 2} {G : I → Reference.Source}
    {p₀ : Seminorm ℝ (SpinTest 2)} {C : ℝ}

local notation "R" => MvPowerSeries (Fin r) ℝ

theorem read_ordinary
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto w l₀ (𝓝 0))
    (hs : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (ha : ∀ᶠ i in l₀, Critical.Interaction.Conformal (V.kernel (w i)) (V.exponent (w i)))
    {Y : Flow.Family → R} {D : Module.End R (κ → R)}
    (hd : ∀ v, Mark.gram t.frame W.form (D v) = v)
    (hp : t.book.Printed W.form D t.frame Y)
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = t.frame.slice t.gain.sheet η.width)
    (hr : ∀ i, Grade.Realizes a.drift (scaled t.frame (t.gain.raised Y) η.val i)
      (fun v => x v i)) :
    ∀ᶠ i in l₀,
      Precision.Probe.Ordinary η (X.F.put X.o η.width (J.move (x (w i))))
        (V.kernel (w i)) (V.exponent (w i)) ∧
      Slot.dimension X.o η (J.move (x (w i))) = V.exponent (w i) := by
  have ht := stamped t J V hi hg hz hs ha hd hp hx hr
  have hb : Tendsto (J.move ∘ x ∘ w) l₀ (𝓝 X.base) := by
    have hu := (J.move.continuous.tendsto _).comp (hx.continuousAt.tendsto.comp hz)
    rw [h₀,J.initial] at hu
    exact hu
  filter_upwards [ht,hb.eventually (High.Leading.sensor X),hz.eventually (V.amplitude hi hg),
    hz.eventually (V.signed_kernel hi hg),ha,hs] with i ht' hv hamp hsig hc he
  obtain ⟨T⟩ := ht'
  have hK := Spherical.Projection.Coupling.Tower.normalized hc (hsig he) (hamp he)
  have heq : Mark.Agrees T.stamp.L (V.kernel (w i)) (V.exponent (w i)) := by
    rw [T.kernel]
    exact Grade.law_agrees _ _
  exact ⟨Precision.Visit.ordinary_stamp T.stamp T.kernel,
    (hv T.stamp heq (fun n c x _ π => V.exchangeable _ n π c x) hK).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
