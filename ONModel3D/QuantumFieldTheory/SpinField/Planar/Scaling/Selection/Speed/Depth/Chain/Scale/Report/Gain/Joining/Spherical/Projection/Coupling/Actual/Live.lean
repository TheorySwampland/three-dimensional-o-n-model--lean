module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Stationary
import Mathlib.Tactic.Linarith

/-! Keep the kernel and exponent on the original measured zero set, with one local chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian Stress
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart finite_chart field_print)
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
    (L : Chain.Scale.Cap.Physical.Layout hν S p₀ sp e q) (s : Chain.Scale.Cap.Physical.Stationary v)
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

variable (hS : IsRawField S) (hp : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀)
    (ha : Selection.Return.Local.Smooth.Available s.setup)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (hc : W.seed.Cubic) (hk : 0 < k) (he : width m = (3^L.a)^k)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (hβ : β = width m) (ht : t.spacious) (hp₁ : t.PointRows)

open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open UniqueCFT.Rigidity.Arc (complexSeries)
open QFTInfra.Foundation

variable {ξ : Wide} {X : Supply κ₁ Q Δ p d u ξ}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀) {τ : Type} [Fintype τ] {g : τ → (Fin s.rank → ℝ) → ℝ}

local notation "small₁" =>
  𝓝[Set.ofPred (fun z : Fin s.rank → ℝ => (fun i => g i z) = 0)] 0
include hS hp hQ ha hs hc hk he hη hr hβ ht hp₁ in
theorem live (hm : 0 < μ.val) (hμ : μ.val < η.val) (hw : μ.val ≤ ξ.val)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∃ (D : Module.End R₀ (κ₁ → R₀)) (Y : Flow.Family → R₀), ∃ x,
      FieldPrint t W D Y ∧ (∀ n, FieldChart t J W D Y n μ x) ∧
      Tendsto (localTable t J μ ∘ x) small₁ (𝓝 X.base) ∧
      ∃ C > (0:ℝ), ∀ᶠ z in small₁,
        V.exponent z ∈ Set.Ioo (0:ℝ) 1 ∧ 2 ≤ 3-V.exponent z ∧
        ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
          Observed t X (V.kernel z) (V.exponent z) (x z) (localTable t J μ (x z)) b := by

  obtain ⟨D,Y,x,hY,hx,hv,C,hC,hb⟩ := stationary L s W t hS hp hQ ha hs hc hk he hη hr
    hβ ht hp₁ J V hm hμ hw hi hg
  refine ⟨D,Y,x,hY,hx,hv.mono_left nhdsWithin_le_nhds,C,hC,?_⟩
  have hh := V.analytic_height.continuousAt.tendsto
  rw [V.at_zero] at hh
  have hz : ∀ᶠ z in small₁, (fun i => g i z) = 0 := self_mem_nhdsWithin
  have hd := hh.eventually (Ioo_mem_nhds sp.positive sp.small)
  filter_upwards [hz,hb.filter_mono nhdsWithin_le_nhds,
    hd.filter_mono nhdsWithin_le_nhds] with z hz hb hd
  exact ⟨hd,by linarith only [hd.2],hb hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
