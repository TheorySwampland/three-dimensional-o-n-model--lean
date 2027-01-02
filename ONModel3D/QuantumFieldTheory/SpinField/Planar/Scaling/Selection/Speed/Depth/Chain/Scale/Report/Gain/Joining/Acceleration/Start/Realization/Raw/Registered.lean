module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw.Registration

/-! Read the same stationary Taylor row and sample value with an arbitrary high period. The registration ignores the auxiliary sampling labels. -/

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

variable {R : ℝ → Table.Map (Shield.Frontier.Letter.Activation.Record.Arc.Surface.State I₀ Z M m₁)}
    (hT : AnalyticAt ℝ R 0) (hR : Shield.Frontier.Letter.Activation.Record.Arc.Surface.Reads u₁ R 0 (fun _ => 1) (registered W f V M γ))
local notation "P₀" => Graph.chosen (Spherical.Projection.Registration.Model.guard M) (Subtype.val (Flow.Frame.ratio F₀))

include hγ h₀ hR

include hi hG ht hstat in
theorem registered_value :
    ∀ᶠ i in l, ∀ q : Flow.Grade.Raw f.gain f.book η C B Δ,
      q.K = V.kernel (γ (t i)) → q.δ = V.exponent (γ (t i)) →
      ∀ w : W₀, p₁ u₁ w * R (t i) w = Mixed.Magnetic.Raw.globalAt q M w.2.val := by
  filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually hR,
    registration W f V hi hG hγ h₀ ht hstat (η := η) (C := C) (B := B)
      (I₀ := I₀) (Z := Z)] with i h' ht' q hk hδ w
  exact (h' w).trans ((one_mul _).trans (ht' q hk hδ M w.1 w.2.val).symm)

include hT in
theorem registered_row (w₀ : W₀) (n : ℕ) :
    p₁ u₁ w₀ * (((n+1 : ℕ):ℝ) * Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 R (n+1) w₀) =
      row b₀ F₀ L₀ γ w₀.2.val (P₀ w₀.2.val) n := by
  let L := p₁ u₁ w₀ • Table.eval w₀
  let v := scalar b₀ F₀ L₀ w₀.2.val (P₀ w₀.2.val) ∘ γ
  have he' : L ∘ R =ᶠ[𝓝 (0:ℝ)] v := by
    filter_upwards [hR] with t ht
    exact (show p₁ u₁ w₀ * R t w₀ = _ from (ht w₀).trans (one_mul _))
  have hm := Shield.Frontier.Letter.Activation.Record.Arc.measured hT L
  have hD : Expands (deriv v) (row b₀ F₀ L₀ γ w₀.2.val (P₀ w₀.2.val)) :=
    Realization.expands f.book V.physical (V.unit f.result.valid f.result.control.unit)
      hγ h₀ _ _
  have hh := congrFun (hm.unique hD (by simpa only [zero_add] using he'.deriv)) n
  rw [mul_left_comm]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Raw
end
