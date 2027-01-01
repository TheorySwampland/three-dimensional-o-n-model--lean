module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Prescribed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil

/-! On the same approaching sequence, the measured fields supply samples with the analytic extension's precise table, exponent and inverse. -/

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

include hd hX hi hG hγ h₀ ht hstat hx hdata e₀

theorem samples :
    ∃ C B : ℝ, ∀ᶠ i in l, ∃ q : Sample f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) ∧ Matches (x ∘ γ) (D₁) (δ₀) (t i) q := by
  have hz : Tendsto (γ ∘ t) l (𝓝 0) := by
    have hh := hγ.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    rwa [h₀] at hh
  have hy := (hx 0).analytic.continuousAt.tendsto.comp hz
  rw [(hx 0).base] at hy
  obtain ⟨C,_,hC⟩ := f.gain.uniform hy
  have hu := V.unit f.result.valid f.result.control.unit
  have hq (i : f.frame.Tone) : Flow.Grade.Realizes a.drift
      (Print.scaled f.frame (f.gain.raised X) η.val i) (fun z => x z i) :=
    Flow.Grade.Realizes.of_sample (((Table.eval i).analyticAt _).comp (hx 0).analytic)
      (fun n => ((hx n).graded i).symm)
  have hp := V.physical.printed_on (η := η) f.gain hu hd hX hi hG a.experiment.zero
    (hx 0).analytic hq f.result.valid.fit
  have hδ := (V.exponent_limit hz).eventually
    (Icc_mem_nhds (sub_lt_self Δ one_pos) (lt_add_one Δ))
  refine ⟨C,matrixBound (D₁ 0),?_⟩
  filter_upwards [hdata,hstat,hC,hδ,e₀.small ht,hz.eventually (V.reads hi hG),hz.eventually hp]
    with i hi' hs' hc' hd' he hR hP
  have hr' := hR hs' hi'.conformal
  have hL := hr'.law_eq hi'.conformal
  have hu' := hP hs' (by rw [hL]; exact Flow.Grade.law_similar hi'.conformal)
    (by rw [hL]; exact hr'.empty)
  rw [hL] at hu'
  exact ⟨⟨P₀ i,_,_,hi',hd',(D₁ (t i)).toLinearMap,hu'.1,matrix_bound f e₀ he,
    x (γ (t i)),hu'.2,hc'⟩,rfl,rfl,rfl,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
