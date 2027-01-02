module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Scheduled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldFamily

/-! Choose the positive width after the high detector and before its depth, preserving the entire real chart, all orders and the same physical block schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

open Filter Network Network.Flow Critical NonGaussian Stress
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Cap.Physical (Layout)
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart finite_chart)
open Precision.Seed.Bare.Rooted.Stable (ReadsFirst)
open scoped Topology

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

variable {κ ι : Type} [Fintype κ] [Fintype ι] [Nonempty κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} [FiniteDimensional ℝ (low Q Δ 44)]
    {ν : Collision.State} {S : LatticeFamily} {p₀ : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal 44)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    (L : Layout hν S p₀ sp e q) (s : Chain.Scale.Cap.Physical.Stationary v)
    {σ : ℝ} (W : Fields s.coordinates (Δ+2*σ))
    {η μ θ : Wide} {k : ℕ}
    {κ₁ ι₁ : Type} [Fintype κ₁] [Fintype ι₁]
    [MeasurableSpace κ₁] [DiscreteMeasurableSpace κ₁]
    [MeasurableSpace ι₁] [DiscreteMeasurableSpace ι₁]
    {p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ P)] [FiniteDimensional ℝ (low Q Δ p)]
    {e₁ : OrthonormalBasis κ₁ ℝ (low Q Δ P)}
    {q₁ : OrthonormalBasis ι₁ ℝ (sector sp.system sp.orthogonal P)}
    {r₀ r₁ price : ℝ} {β j : ℕ} {c₀ : κ₁ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ₁ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e₁ q₁ s.setup.orthonormalBasis r₀ r₁ L.A β j c₀ d₀ price)

local notation "R₀" => MvPowerSeries (Fin s.rank) ℝ
local notation "f₀" => Chain.Scale.Cap.Physical.Template.withPoint
  (L.first.template s.setup.orthonormalBasis)

variable (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (ha : Selection.Return.Local.Smooth.Available s.setup)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^L.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (hβ : β = width m) (ht : t.spacious) (hp₁ : t.PointRows)
    {D : Module.End (MvPowerSeries (Fin s.rank) ℝ) (κ₁ → MvPowerSeries (Fin s.rank) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin s.rank) ℝ}
    (hF : FieldPrint t W D Y)


open High (Supply)
open High.Reprice (Transport)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation

variable {ξ : Wide} {X : Supply κ₁ Q Δ p d u ξ}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀) {τ : Type} [Fintype τ] {g : τ → (Fin s.rank → ℝ) → ℝ}

open Acceleration
open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Report (Law)
open Precision.Seed.Bare.Rooted (FieldFamily)
open Reference (Reader)
open Speed.Depth.Chain.Lookup.Symmetry

variable {ψ : RealTest} {i₀ j₀ n₀ w : ℕ} {f : Piece.Row i₀ j₀ → RealTest}
    {g₀ : ↥(box n₀) → RealTest}
    {D₀ : (Tag.Slot (Piece.Row i₀ j₀) ↥(box n₀) → ℝ) → Law (A × Tag.Bits)}
    {P₀ : Calibration.Stationary.Support ψ f g₀ D₀}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)}
    {ε : ℝ} {hε : 0 < ε} {aux : ℕ → Prop}

include hS hp hQ ha hs hc hk he hη hr hβ ht hp₁ in
theorem synchronized (hη₀ : 0 < η.val)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hfamily : FieldFamily t J W)
    (hsched : ArmedScheduled t J w σ P₀ ρ T₁ hε aux) :
    ∃ (D : Module.End R₀ (κ₁ → R₀)) (Y : Flow.Family → R₀), FieldPrint t W D Y ∧
      ∃ v₁ ∈ Set.Ioo P₀.outer u,
      ∀ᶠ x₀ in 𝓝[>] (0:ℝ), ∃ μ θ : Wide,
        0 < μ.val ∧ μ.val = x₀/2 ∧ θ.val = x₀ ∧ θ.val < η.val ∧
        ∃ (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10),
          Letter.Period.Magnetic.Placement.loss X.F θ.val ≤ σ ∧
          Presented.{uΞ} t J V D Y g μ (hw.le.trans hθ) ∧
          ScheduleAt t J w σ P₀ ρ T₁ hε aux v₁ hw hθ := by
  obtain ⟨D,Y,hF',_⟩ := hfamily
  obtain ⟨v₁,hv,hs₁⟩ := hsched
  refine ⟨D,Y,hF',v₁,hv,?_⟩
  filter_upwards [hs₁,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη₀)] with x₀ hx₀ hx'
  obtain ⟨μ,θ,hm,hm',ht',hw,hθ,hl,hsamp⟩ := hx₀
  have hb : θ.val < η.val := by rw [ht']; exact hx'
  have hp₂ := positive.{uΞ} L s W t hS hp hQ ha hs hc hk he hη hr hβ ht hp₁ hF' J V
    hm (hw.trans hb) hi hg
  obtain ⟨x,hx,hxa⟩ := hp₂
  refine ⟨μ,θ,hm,hm',ht',hb,hw,hθ,hl,⟨x,hx,?_⟩,hsamp⟩
  intro γ hγ hγ'
  obtain ⟨h₀,hx',hy,hy',h₁⟩ := hxa γ hγ hγ'
  exact onArc t J V (hw.le.trans hθ) hγ hγ' h₀ hx' hy hy' h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
