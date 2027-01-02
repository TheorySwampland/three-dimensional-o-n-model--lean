module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Matched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Match

/-! Use the measured first chart and both endpoint tables to recover a single analytic insertion vector field for the actual graded high frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe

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
    (hc : W.seed.Cubic) (hk : 0 < k) (hβ : β = (3^L.a)^k)
    {l : ℕ} (hl : 0 < l) (he : width m = β^l)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (ht : t.spacious) (hp₁ : t.PointRows)
    {D : Module.End (MvPowerSeries (Fin s.rank) ℝ) (κ₁ → MvPowerSeries (Fin s.rank) ℝ)}
    {Y : Flow.Family → MvPowerSeries (Fin s.rank) ℝ}
    (hF : FieldPrint t W D Y)

include hS hp hQ ha hs hc hk hβ hl he hη hr ht hp₁ hF

theorem driver (hm : 0 < μ.val) (hμ : μ.val < η.val) :
    t.gain.Extends s.coordinates.drift Y μ ∧
    ∃ B, Acceleration.Start.Realization.Probe.Driven s.coordinates.drift s.coordinates.inverse
      (fun M => Chain.Scale.Cap.Physical.period_basis W s.neutral M t) B := by
  let _ := t.nonempty
  obtain ⟨D₀,X,hD,hX,h₀,_,g,hg,hread⟩ := hr
  have hfull : width m = (3^L.a)^(k*l) := by rw [he,hβ,pow_mul]
  have hfirst := (f₀).short_bare W s.neutral hD hX hν hS hp hQ sp.small s.outer s.inner
    ha hs (L.first.template s.setup.orthonormalBasis).withPoint_rows hc (Nat.mul_pos hk hl) hfull
  have hhigh := Chain.Scale.Cap.Physical.period_bare W s.neutral t hF.dual hF.words hν hS hp hQ
    sp.small s.outer s.inner ha ht hp₁ hc hl he
  have h := (f₀).room (q := 1/3) le_rfl (by norm_num) hη
  let p₁ := (f₀).placement (1/3) le_rfl
  obtain ⟨z,hz⟩ := (f₀).graded_match W s.neutral hD hX h p₁ t hc (Nat.mul_pos hk hl) hfull hβ
    (hm.trans hμ) hη h₀ hfirst hhigh
  have hC := Flow.Grade.transition_analytic (f₀).result t h p₁
  obtain ⟨hE,J,x,hJ,hx,hb,hu⟩ := t.gain.paired_chart s.setup s.coordinates s.neutral hν hS hp hQ
    s.outer s.reciprocal z t.result.valid.fit hη hm hμ h₀ hF.base hC hg hread
  have hs₀ := Acceleration.Start.Realization.Probe.matched z hm hμ hη hg hread hx hb hu hC hJ
    s.coordinates.marker (fun _ _ => Joint.Arc.marker_speed s.coordinates)
  rw [hz] at hs₀
  exact ⟨hE,_,hs₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe
end
