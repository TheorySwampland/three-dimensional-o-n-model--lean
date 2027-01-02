module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Agreement

/-! Fix the inverse and price budget at the original normalized kernel. Neither depends on a nonzero arc parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw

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

variable [l.NeBot] (hx : ∀ n, ChartPrint f.gain a.drift X n η x)
    (hI : Low.Inner v) (hΔ : Δ < 1)
    (e₀ : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension.Input f.gain η (x ∘ γ) (inverse W f V (γ := γ)) (V.exponent ∘ γ) Δ d₁)
local notation "δ₀" => Flow.Grade.Survey.exponent V ∘ γ
local notation "D₁" => inverse W f V (γ := γ)

open Equator.Rigid (normalizedKernel)

def central (F : Flow.Frame κ) (Q : FieldLaw 2) (Δ : ℝ) :=
  (LinearMap.toContinuousLinearMap (gram F (Flow.Grade.law (normalizedKernel Q) Δ)))⁻¹ʳ

include hi hG in
theorem base : V.lifted 0 = Flow.Grade.law (normalizedKernel Q) Δ := by
  have hz : (fun i => g₀ i 0) = 0 := funext (hi.zero fun i => by
    rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,a.experiment.zero,Complex.ofReal_zero])
  have hh := ((V.raw_reads hi hG).self_of_nhds hz).raw_law_eq (V.exchangeable 0)
  rw [V.kernel_zero,V.at_zero] at hh
  exact hh

include hi hG h₀ in
theorem inverse_zero :
    inverse W f V (γ := γ) 0 = central f.frame Q Δ := by
  rw [inverse,h₀,Flow.Grade.matrixAt,base W V hi hG]
  rfl

include hi hG h₀ in
theorem scalar_zero (G : Graph) (s : Atlas.Space) :
    scalar b₀ F₀ L₀ G s (γ 0) =
      G.value s f.book (Flow.Grade.law (normalizedKernel Q) Δ) (central f.frame Q Δ).toLinearMap f.frame := by
  have he : Flow.Grade.dualAt f.frame V.lifted (γ 0) =
      (inverse W f V (γ := γ) 0).toLinearMap := rfl
  rw [scalar,he,inverse_zero W f V hi hG h₀,h₀,base W V hi hG]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw
end
