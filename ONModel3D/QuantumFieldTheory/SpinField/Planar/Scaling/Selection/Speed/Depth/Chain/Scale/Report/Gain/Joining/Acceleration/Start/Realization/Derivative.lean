module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Tiled

/-! The actual full-sphere derivative has an expansion whose coefficients are the limits of the calibrated root and cut integrals over the physical cells. -/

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

variable [l.NeBot] (hx : ∀ n, ChartPrint f.gain a.drift X n η x)

open MeasureTheory
open Spherical.Atlas (area)
open Spherical.Projection.Registration (Model)
open Aperture (piece pieced reading Calibrated)
open Residue (Expands)

variable [Nonempty κ] (hΔ : Δ < 1)
    {M : Spherical.Projection.Registration.Model f.frame} {β : Type} {p₀ : β → Atlas.Space} {r₀ : ℝ} {U : Finset β}
    {A₀ : ℕ} {z₀ : Fin (Atlas.count A₀) → Atlas.Space}


def elected (M : Spherical.Projection.Registration.Model f.frame) (G : Graph) :=
  Graph.chosen M.guard f.frame.ratio.val G

omit [Nonempty κ] in
include hγ h₀ in
theorem actual_expansion (M : Spherical.Projection.Registration.Model f.frame) (G : Graph) :
    Expands (deriv (scalar b₀ F₀ L₀ G (elected f M G) ∘ γ))
      (row b₀ F₀ L₀ γ G (elected f M G)) :=
  expands f.book V.physical (V.unit f.result.valid f.result.control.unit) hγ h₀ G _

include hd hX hν hS hg hQ ha hs hr hc hi hG hγ h₀ ht hstat hx hΔ

theorem physical_coefficient (n : ℕ) :
    ∃ (φ : QuotientRing (Fin r) a.drift n →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing (Fin r) a.drift (n+1) →ₐ[ℝ] RealJet (n+1))
        (b : Station p w W le_rfl φ ψ (room f hη) f.result.solution (f.gain.down ∘ x)
          (graded W w n f)) (k : ℕ → Jet ℂ n),
      b.sheet.book = f.book ∧ b.Printed D X ∧ Calibrated b k ∧
      ∀ (G : Graph), M.Valid p₀ r₀ U G → M.radius*r₀ ≤ 1 → 0 < A₀ →
        (∀ i, ‖z₀ i‖ = 1) → (∀ i, G.Clearance (M.guard/2) f.frame.ratio.val (z₀ i)) →
        ∀ E, MeasurableSet E → 0 < area.real E → ∀ δ > 0,
          let R := fun z => reading b D k E G z δ
          (∀ᶠ j in atTop, ∀ i, IntegrableOn (fun y => top n (R (z₀ i) j y))
            (Atlas.chart (z₀ i) ⁻¹' piece i)) ∧
          Tendsto (pieced z₀ R (top n)) atTop (𝓝 (row b₀ F₀ L₀ γ G (elected f M G) n)) := by
  obtain ⟨φ,ψ,b,hb,hP,hv⟩ := active W w f hd hX p hν hS hg hQ ha hs hr hc hη V
    hi hG hγ h₀ ht hstat hx n
  obtain ⟨k,hk⟩ := Aperture.calibration hΔ hν hS hg hQ b
  refine ⟨φ,ψ,b,k,hb,hP,hk,fun G hG₀ hR hl hn hf E hE hE' δ hδ => ?_⟩
  dsimp only
  rw [← hv]
  exact Aperture.tiled hP hc hΔ hν hS hg hQ hk hG₀ hR hl hn hf hE hE' hδ (top n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
