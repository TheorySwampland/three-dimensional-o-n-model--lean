module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Real

/-! At an arbitrary power of the high period all widths of the transported table have the same measured coefficients on the physical curve. -/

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
    [FiniteDimensional ℝ (low Q Δ P)] {β j l₀ : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (w : Neutral s)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame W.form (D z) = z) (hX : f.book.Printed W.form D f.frame X)
    {ν : Collision.State} {S : LatticeFamily} {g : RealTest}
    {he : Low.Outer v} {z : Level s he 3} (p : Projection z)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S g)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows) (hc : W.seed.Cubic) (hl : 0 < l₀)
    (heq₀ : Stress.Fixed.Construction.Mesh.Root.Block.width m = β^l₀)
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

open Shield.Frontier.Letter.Activation.Record.Arc (coeff measured)
open Residue (Expands)
variable {M : Spherical.Projection.Registration.Model f.frame}
    {m₁ : ℕ} {I₀ Z : Type} {u₁ : Flow.Wide}
    {T : Flow.Wide → ℝ → Table.Map (Shield.Frontier.Letter.Activation.Record.Arc.Surface.State I₀ Z M m₁)}
local notation "W₀" => Shield.Frontier.Letter.Activation.Record.Arc.Surface.State I₀ Z M m₁
local notation "p₁" => Shield.Frontier.Letter.Activation.Record.Arc.Surface.charge

open Calibration.Parent.Seed
variable [l.NeBot] {hη₀ : η.val ≤ 1/10}
    {p₀ u₀ d₀ : ℝ} [FiniteDimensional ℝ (low Q Δ p₀)]
    {θ₀ : Flow.Wide} {X₀ : Calibration.High.Supply κ Q Δ p₀ d₀ u₀ θ₀}
    {J : Calibration.High.Reprice.Transport f.result.valid f.result.bound f.gain X₀}
    (o : Orbit.OnArc.{uΞ} f J V g₀ η hη₀ x γ)
    {d₁ : ℝ}
    (E : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input f.gain η (x ∘ γ)
      (Orbit.inverse (X₀.atWidth η hη₀) ∘ (J.move ∘ (x ∘ γ))) (V.exponent ∘ γ) Δ d₁)

include hi hG hγ h₀ ht hstat o

theorem held (I₀ Z : Type) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (M : Spherical.Projection.Registration.Model f.frame)
      (u : Shield.Frontier.Letter.Activation.Label I₀ Z) (G : Graph),
      E.raw f.book M y u G = registered W f V M γ y u G := by
  obtain ⟨_,_,_,_,_,_,_,C,_,B,_,hr⟩ := o
  have hu := V.unit f.result.valid f.result.control.unit
  have hz' : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt
  have hreg := registration W f V hi hG hγ h₀ ht hstat
    (η := η) (C := C) (B := B) (I₀ := I₀) (Z := Z)
  have hm : ∀ᶠ y in 𝓝 (0:ℝ), ∀ G s, AnalyticAt ℝ (scalar b₀ F₀ L₀ G s ∘ γ) y := by
    filter_upwards [hγ.eventually_analyticAt,hz'.eventually (common f.book V.physical hu)]
      with y hy he' G s
    exact (he' G s).comp hy
  obtain ⟨r,hr',hh⟩ := _root_.Metric.eventually_nhds_iff.mp hm
  filter_upwards [_root_.Metric.ball_mem_nhds (0:ℝ) (lt_min hr' E.pos)] with y hy M u G
  refine Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.read_interval
    (f := E.value f.book M G) (g := fun y => registered W f V M γ y u G)
    (lt_min hr' E.pos) (min_le_right ..) ht
    (fun _ h => hh (lt_of_lt_of_le h (min_le_left ..)) G _) ?_ hy
  filter_upwards [hr I l t ht hstat,hreg,E.small ht] with i hq he hs'
  obtain ⟨_,q,_,hδ,hx,hD,hK,_⟩ := hq
  exact (E.raw_value f.result.valid.fit q ⟨hδ,hx,hD⟩ hs' M G).trans
    (he q hK hδ M u G)

theorem held_reads {R : ℝ → Table.Map (Shield.Frontier.Letter.Activation.Record.Arc.Surface.State I₀ Z M m₁)}
    (h : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Reads u₁ R 0 (fun _ => 1) (E.raw f.book M)) :
    Shield.Frontier.Letter.Activation.Record.Arc.Surface.Reads u₁ R 0 (fun _ => 1) (registered W f V M γ) := by
  filter_upwards [h,held W f V hi hG hγ h₀ ht hstat o E I₀ Z] with y hr he' a
  rw [hr a,he']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw
end
