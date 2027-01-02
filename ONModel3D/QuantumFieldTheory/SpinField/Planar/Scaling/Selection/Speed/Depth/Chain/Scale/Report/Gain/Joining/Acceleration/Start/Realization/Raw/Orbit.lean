module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation

/-! A transported presentation uses the same inverse and mixed readings as the stationary survey. The identification holds before reflection positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw

universe uΞ

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates Neutral)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Insertion.Physical (Station construct)
open Selection.Return.Local (Level Projection)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Chain.Scale.Cap.Physical (graded graded_reading graded_boundary)
open Precision.Seed.Bare.Rooted (ChartPrint)
open Filter
open scoped Classical Topology Matrix

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)
    {P a₀ a₁ price q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (w : Neutral s)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q (Stress.Fixed.Construction.Mesh.Root.Block.width m) j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame W.form (D z) = z) (hX : f.book.Printed W.form D f.frame X)
    {ν : Collision.State} {S : LatticeFamily} {g : RealTest}
    {he : Low.Outer v} {z : Level s he 3} (p : Projection z)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S g)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows) (hc : W.seed.Cubic)
    {η : Flow.Wide} (hη : η.val ≤ 1/10)
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone}

open Spherical
open Spherical.Mixed (Graph)
open Network.Flow.Grade (Sample Survey)
variable {κ₀ : Type} [Fintype κ₀] {F₀ : Flow.Frame κ₀} {o₀ : F₀.Tables}
    {η₀ : Flow.Wide} (V : Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {g₀ : τ → (Fin r → ℝ) → ℝ}
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g₀)
    (hG : ∀ i, AnalyticAt ℝ (g₀ i) 0)
    {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    {I : Type uΞ} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    (hstat : ∀ᶠ i in l, (fun j => g₀ j (γ (t i))) = 0)
    {B C : ℝ}

local notation "L₀" => Flow.Grade.Survey.lifted V
local notation "F₀" => Flow.Grade.Template.frame f
local notation "b₀" => Flow.Grade.Template.book f

open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
open scoped Ring
variable {d₁ : ℝ}
    {Y₀ : ℝ → Table.Map f.frame.Tone}
    {D₀ : ℝ → ((κ → ℝ) →L[ℝ] κ → ℝ)} {δ : ℝ → ℝ}

variable [l.NeBot] (hx : ∀ n, ChartPrint f.gain a.drift X n η x)
    (hI : Low.Inner v) (hΔ : Δ < 1)
    (e₀ : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input f.gain η (x ∘ γ) (inverse W f V (γ := γ)) (V.exponent ∘ γ) Δ d₁)
local notation "δ₀" => Flow.Grade.Survey.exponent V ∘ γ
local notation "D₁" => inverse W f V (γ := γ)

open Calibration.Parent.Seed
variable {p₀ u₀ d₀ : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {θ₀ : Flow.Wide} {X₀ : Calibration.High.Supply κ Q Δ p₀ d₀ u₀ θ₀}
    {J : Calibration.High.Reprice.Transport f.result.valid f.result.bound f.gain X₀}
    (o : Orbit.OnArc.{uΞ} f J V g₀ η hη x γ)
    (E : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input f.gain η (x ∘ γ)
      (Orbit.inverse (X₀.atWidth η hη) ∘ (J.move ∘ (x ∘ γ))) (V.exponent ∘ γ) Δ d₁)

local notation "D₂" => Orbit.inverse (X₀.atWidth η hη) ∘ (J.move ∘ (x ∘ γ))

include ht hstat o

omit [l.NeBot] [Fintype τ] in
theorem presented :
    ∃ C B : ℝ, ∀ᶠ i in l, ∃ q : Flow.Grade.Raw f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) ∧ Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Fits (x ∘ γ) (D₂) (V.exponent ∘ γ) (t i) q := by
  obtain ⟨_,_,_,_,_,_,_,C,_,B,_,hr⟩ := o
  refine ⟨C,B,?_⟩
  filter_upwards [hr I l t ht hstat] with i hi'
  obtain ⟨_,q,_,hδ,hx,hD,hK,_⟩ := hi'
  exact ⟨q,hK,hδ,hx,hD⟩

include hi hG hγ h₀

theorem orbit_inverse :
    (D₂) =ᶠ[𝓝 (0:ℝ)] (D₁) := by
  obtain ⟨C,B,hq⟩ := presented W f hη V ht hstat o
  refine unique_inverse W f V hi hG hγ h₀ ht hstat (C := C) (B := B)
    (η := η) ?_ o.2.2.2.2.2.2.1
  filter_upwards [hq] with i hi'
  obtain ⟨q,hk,hδ,_,hD⟩ := hi'
  exact ⟨q,hk,hδ,hD⟩

theorem orbit_observed (I₀ Z : Type) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (M : Spherical.Projection.Registration.Model f.frame)
      (u : Shield.Frontier.Letter.Activation.Label I₀ Z) (G : Graph),
      E.raw f.book M y u G = observed W f V M γ y u G := by
  obtain ⟨C,B,hq⟩ := presented W f hη V ht hstat o
  exact observed_germ W f V hi hG hγ h₀ ht hstat E hq I₀ Z

theorem orbit_reads {M : Spherical.Projection.Registration.Model f.frame}
    {m₁ : ℕ} {I₀ Z : Type} {u : Flow.Wide}
    {R : ℝ → Table.Map (Shield.Frontier.Letter.Activation.Record.Arc.Surface.State I₀ Z M m₁)}
    (h : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Reads u R 0 (fun _ => 1) (E.raw f.book M)) :
    Shield.Frontier.Letter.Activation.Record.Arc.Surface.Reads u R 0 (fun _ => 1) (observed W f V M γ) := by
  filter_upwards [h,orbit_observed W f hη V hi hG hγ h₀ ht hstat o E I₀ Z] with y hr he w
  rw [hr w,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw
end
