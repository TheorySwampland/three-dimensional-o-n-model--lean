module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Raw.Reading

/-! At an arbitrary high period a real raw sample reads the very same physical chart, with no selection of a new inverse on its initial graph. -/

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
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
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

def registered (W : Fields a α)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price)
    (V : Survey W o₀ η₀) (M : Spherical.Projection.Registration.Model f.frame)
    (γ : ℝ → Fin r → ℝ) (z : ℝ) (_ : Shield.Frontier.Letter.Activation.Label I₀ Z)
    (G : Graph) :=
  scalar f.book f.frame V.lifted G (Graph.chosen M.guard f.frame.ratio.val G) (γ z)

include hi hG hγ h₀ ht hstat in
theorem registration :
    ∀ᶠ i in l, ∀ q : Flow.Grade.Raw f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) → q.δ = V.exponent (γ (t i)) →
      ∀ (M : Spherical.Projection.Registration.Model f.frame)
        (u : Shield.Frontier.Letter.Activation.Label I₀ Z) (G : Graph),
      Mixed.Magnetic.Raw.globalAt q M G = registered W f V M γ (t i) u G := by
  have hu := V.unit f.result.valid f.result.control.unit
  have hz' : Tendsto (γ ∘ t) l (𝓝 0) := by
    have hh := hγ.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    rwa [h₀] at hh
  filter_upwards [hstat,hz'.eventually (V.raw_reads hi hG),
    hz'.eventually (V.physical.dual hu).1] with i he' hread hd' q hk hδ M u G
  have hL : q.L = V.lifted (γ (t i)) := by
    rw [Flow.Grade.Raw.L,hk,hδ]
    exact ((hread he').raw_law_eq (V.exchangeable _)).symm
  have hD : q.D = Flow.Grade.dualAt f.frame V.lifted (γ (t i)) := by
    have hj : Function.Injective (gram f.frame q.L) :=
      (LinearMap.injective_iff_surjective).mpr fun z => ⟨q.D z,q.right z⟩
    refine LinearMap.ext fun z => hj ?_
    rw [show gram f.frame q.L (q.D z) = z from q.right z,hL]
    exact (hd' z).symm
  rw [Mixed.Magnetic.Raw.globalAt,hL,hD]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw
end
