module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Registered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Real

/-! There is a single real interval on which the holomorphic extension reads all mixed graphs at all poles as their realized physical scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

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
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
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

variable (hx : ∀ n, ChartPrint f.gain a.drift X n η x)
    {P₀ : I → FieldLaw 2}
    (hdata : ∀ᶠ i in l, Spherical.Data (P₀ i) (V.kernel (γ (t i))) (V.exponent (γ (t i))))
    (e₀ : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input f.gain η (x ∘ γ) (inverse W f V (γ := γ)) (V.exponent ∘ γ) Δ d₁)
local notation "δ₀" => Flow.Grade.Survey.exponent V ∘ γ
local notation "D₁" => inverse W f V (γ := γ)

include hγ h₀ in
theorem uniform :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (G : Graph) (s : Atlas.Space), AnalyticAt ℝ
      (scalar b₀ F₀ L₀ G s ∘ γ) y := by
  have hu := V.unit f.result.valid f.result.control.unit
  have hz : Tendsto γ (𝓝 0) (𝓝 0) := h₀ ▸ hγ.continuousAt
  filter_upwards [hγ.eventually_analyticAt,hz.eventually (common f.book V.physical hu)]
    with y hy he G s
  exact (he G s).comp hy

variable [l.NeBot]
include hd hX hi hG hγ h₀ ht hstat hx hdata e₀

theorem exact_interval :
    ∃ r > 0, r ≤ d₁ ∧ ∀ (G : Graph) (s : Atlas.Space),
      Set.EqOn (fun y => Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.read y (G.value s b₀ e₀.L e₀.V F₀))
        (scalar b₀ F₀ L₀ G s ∘ γ) (_root_.Metric.ball 0 r) := by
  obtain ⟨C,B,hq⟩ := samples W f hd hX V hi hG hγ h₀ ht hstat hx hdata e₀
  have hm := survey W f V hi hG hγ h₀ ht hstat (η := η) (C := C) (B := B)
  obtain ⟨r,hr,hh⟩ := _root_.Metric.eventually_nhds_iff.mp (uniform W f V hγ h₀)
  refine ⟨min r d₁,lt_min hr e₀.pos,min_le_right ..,fun G s => ?_⟩
  refine read_interval (lt_min hr e₀.pos) (min_le_right ..) ht
    (fun _ hy => hh (lt_of_lt_of_le hy (min_le_left ..)) G s) ?_
  filter_upwards [hq,hm,e₀.small ht] with i hq hi' he
  obtain ⟨q,hk,hq⟩ := hq
  exact (e₀.read_graph f.result.valid.fit q hq he s G).trans (hi' q hk hq.1 G s).symm

theorem exact_germ :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ (M : Spherical.Projection.Registration.Model f.frame) (G : Graph),
      Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.read y (e₀.value b₀ M G) =
        scalar b₀ F₀ L₀ G (Graph.chosen M.guard f.frame.ratio.val G) (γ y) := by
  obtain ⟨r,hr,_,hh⟩ := exact_interval W f hd hX V hi hG hγ h₀ ht hstat hx hdata e₀
  filter_upwards [_root_.Metric.ball_mem_nhds (0:ℝ) hr] with y hy M G
  exact hh G (Graph.chosen M.guard f.frame.ratio.val G) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
