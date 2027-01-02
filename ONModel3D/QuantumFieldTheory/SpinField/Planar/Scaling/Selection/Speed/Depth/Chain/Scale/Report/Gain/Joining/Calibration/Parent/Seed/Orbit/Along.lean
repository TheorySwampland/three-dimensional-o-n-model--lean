module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Locus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Direction

/-! Keep the actual generated law, signed action and high stamp together on one neighborhood for every stationary direction of the lift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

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
    (hc : W.seed.Cubic) (hk : 0 < k) (hbase : β = (3^L.a)^k)
    {l : ℕ} (hl : 0 < l) (he : width m = β^l)
    (hη : η.val ≤ 1/10) (hr : ReadsFirst L s W η)
    (ht : t.spacious) (hp₁ : t.PointRows)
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


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (dc : E →L[ℝ] (Fin s.rank → ℝ))
    {P₀ : E → FieldLaw 2} {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}

include hS hp hQ ha hs hc hk hbase hl he hη hr in
theorem along_power (hm : 0 < μ.val) (hμ : μ.val < η.val)
    (hw : Equator.Rigid.Measured ν S p₀) (hΔ : Δ = Equator.Law.dimension p₀ Q)
    (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hgap : Δ+4*σ < 3/2)
    {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {x : (Fin s.rank → ℝ) → Table.Map t.frame.Tone}
    (hF' : FieldPrint t W D Y) (hx : ∀ n, FieldChart t J W D Y n μ x)
    (hphys : ∀ᶠ z in 𝓝[{z | (fun j => g j (dc z)) = 0}] (0:E),
      let G := Reference.line (Spherical.Moment.generate (V.kernel (dc z)))
      Reference.Generates G (P₀ z) ∧
      Spherical.Physical Q p₁ C G (P₀ z) (V.kernel (dc z)) (V.exponent (dc z)))
    {ι' : Type} [Fintype ι'] (π : (ι' → ℝ) → E) (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    let X₀ := X.atWidth μ (hμ.le.trans hη)
    ∀ᶠ b : ℝ in 𝓝 0, ∀ a : Experiment.Direction (fun z i => g i (dc z)) π,
      let z := π (b • a.val)
      let w := dc z
      Nonempty (Measured t X₀ h k₀ (J.move (x w)) (x w) (P₀ z)
        (V.kernel w) (V.exponent w)) := by
  intro X₀
  let Z := {z : E | (fun j => g j (dc z)) = 0}
  have hz₀ : (0:E) ∈ Z := by
    change (fun j => g j (dc 0)) = 0
    rw [map_zero]
    exact funext (hi.zero fun i => by
      rw [UniqueCFT.Rigidity.Arc.complexSeries_constant,s.coordinates.experiment.zero,
        Complex.ofReal_zero])
  have hn : (𝓝[Z] 0).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (subset_closure hz₀)
  have hdc : Tendsto dc (𝓝[Z] 0) (𝓝 0) := by
    simpa using (dc.continuous.tendsto (0:E)).mono_left
      (show 𝓝[Z] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hs₀ : ∀ᶠ z in 𝓝[Z] 0, (fun j => g j (dc z)) = 0 := self_mem_nhdsWithin
  have he₀ : width m = (3^L.a)^(k*l) := by rw [he,hbase,pow_mul]
  have hmeas := real_locus L s W t hS hp hQ ha hs hc (Nat.mul_pos hk hl) he₀ hη hr J V
    hm hμ hw hΔ h hd hgap hk₀ hi hg hF' hx hdc hs₀ hphys
  exact Experiment.Direction.near (φ := fun z i => g i (dc z))
    (fun i => (hg i).comp_of_eq (dc.analyticAt _) (map_zero _)) hπ hz hmeas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
