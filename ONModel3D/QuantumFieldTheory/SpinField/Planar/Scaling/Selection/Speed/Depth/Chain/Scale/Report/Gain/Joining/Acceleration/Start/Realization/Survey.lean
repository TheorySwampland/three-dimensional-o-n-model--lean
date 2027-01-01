module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Registration

/-! The common analytic realization specializes on the measured stationary sequence to the literal registered magnetic reading, with the same inverse. -/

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

include hi hG hγ h₀ ht hstat in
theorem survey :
    ∀ᶠ i in l, ∀ q : Sample f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) → q.δ = V.exponent (γ (t i)) →
      ∀ (G : Graph) (s : Atlas.Space),
      scalar b₀ F₀ L₀ G s (γ (t i)) = Mixed.Magnetic.localAt q s G := by
  have hu := V.unit f.result.valid f.result.control.unit
  have hz : Tendsto (γ ∘ t) l (𝓝 0) := by
    have hh := hγ.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
    rwa [h₀] at hh
  filter_upwards [hstat,hz.eventually (V.reads hi hG),
    hz.eventually (V.physical.dual hu).1] with i he hread hd' q hk hδ G s
  have hL : V.lifted (γ (t i)) = q.L := by
    have hc := q.data.conformal
    rw [hk,hδ] at hc
    rw [Flow.Grade.Sample.L,hk,hδ]
    exact (hread he hc).law_eq hc
  have hD : Flow.Grade.dualAt f.frame V.lifted (γ (t i)) = q.D := by
    have hj : Function.Injective (gram f.frame q.L) :=
      (LinearMap.injective_iff_surjective).mpr fun z => ⟨q.D z,q.right z⟩
    refine LinearMap.ext fun z => hj ?_
    rw [show gram f.frame q.L (q.D z) = z from q.right z,← hL]
    exact hd' z
  rw [scalar,hD,hL]
  rfl

include hi hG hγ h₀ ht hstat in
theorem global (M : Projection.Registration.Model f.frame) :
    ∀ᶠ i in l, ∀ q : Sample f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) → q.δ = V.exponent (γ (t i)) →
      ∀ G : Graph, scalar b₀ F₀ L₀ G (Graph.chosen M.guard f.frame.ratio.val G) (γ (t i)) =
        Mixed.Magnetic.globalAt q M G :=
  (survey W f V hi hG hγ h₀ ht hstat).mono fun _ h q hk hδ G => h q hk hδ G _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
