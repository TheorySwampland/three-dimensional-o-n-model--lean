module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Activated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Axis

/-! Apply the full chart on the entire stationary zero set. Its raw token and the later magnetic observation use the same family, without choosing individual rays. -/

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

open Letter.Period.Magnetic.Print (scaled)

omit [Nonempty κ] in
include hS hp hQ hc hF in
theorem locus (hμ : μ.val ≤ 1/10)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {x : (Fin s.rank → ℝ) → Table.Map t.frame.Tone}
    (hx : ∀ n, FieldChart t J W D Y n μ x) :
    ∀ᶠ z in 𝓝[{z | (fun j => g j z) = 0}] (0 : Fin s.rank → ℝ),
      Nonempty (Token t (X.atWidth μ hμ) (J.move (x z)) (x z) (V.kernel z) (V.exponent z)) ∧
        Spherical.Moment.Signed (V.kernel z) := by
  have hx₀ := ((hx 0).1.weak).analytic
  have hreal : ∀ i, Grade.Realizes s.coordinates.drift (scaled t.frame
      (t.gain.raised Y) μ.val i) (fun v => x v i) := by
    intro i
    exact Grade.Realizes.of_sample (((Table.eval i).analyticAt _).comp hx₀)
      (fun n => ((hx n).1.weak.graded i).symm)
  let Z := {z : Fin s.rank → ℝ | (fun j => g j z) = 0}
  have hz : Tendsto id (𝓝[Z] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have he : ∀ᶠ z in 𝓝[Z] 0, (fun j => g j (id z)) = 0 := self_mem_nhdsWithin
  have hco := V.conformal hi hg hc s.neutral s.outer s.inner sp.small hν hS hp hQ
  have hkt := ((hz.eventually hco).and he).mono fun _ h => h.1 h.2
  let J₀ := J.atWidth t.result.solution.steady μ hμ
  have ht := stamped t J₀ V hi hg hz he hkt hF.dual hF.words hx₀ hreal
  exact ht.and (((hz.eventually (V.signed_kernel hi hg)).and he).mono fun _ h => h.1 h.2)

include hS hp hQ ha hs hc hk he hη hr in
theorem real_locus (hm : 0 < μ.val) (hμ : μ.val < η.val)
    (hw : Equator.Rigid.Measured ν S p₀) (hΔ : Δ = Equator.Law.dimension p₀ Q)
    (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hgap : Δ+4*σ < 3/2)
    {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {x : (Fin s.rank → ℝ) → Table.Map t.frame.Tone}
    {I : Type*} {l₀ : Filter I} [l₀.NeBot] {w : I → Fin s.rank → ℝ}
    {P₀ : I → FieldLaw 2} {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    (hF' : FieldPrint t W D Y) (hx : ∀ n, FieldChart t J W D Y n μ x)
    (hz : Tendsto w l₀ (𝓝 0)) (he' : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (hphys : ∀ᶠ i in l₀, let G := Reference.line (Spherical.Moment.generate (V.kernel (w i)))
      Reference.Generates G (P₀ i) ∧
      Spherical.Physical Q p₁ C G (P₀ i) (V.kernel (w i)) (V.exponent (w i))) :
    let X₀ := X.atWidth μ (hμ.le.trans hη)
    ∀ᶠ i in l₀, Nonempty (Measured t X₀ h k₀ (J.move (x (w i))) (x (w i)) (P₀ i)
      (V.kernel (w i)) (V.exponent (w i))) := by
  intro X₀
  have hb₁ := ((J.move.analyticAt _).comp (hx 0).1.weak.analytic).continuousAt.tendsto.comp hz
  have hbase : (J.move ∘ x) 0 = X₀.base := by
    rw [Function.comp_apply,(hx 0).1.weak.base]
    exact (J.atWidth t.result.solution.steady μ (hμ.le.trans hη)).initial
  rw [hbase] at hb₁
  have hz' : Tendsto w l₀ (𝓝[{z | (fun j => g j z) = 0}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,he'⟩
  have ht' := hz'.eventually (locus L s W t hS hp hQ hc hF' J V (hμ.le.trans hη) hi hg hx)
  exact measured_for L s W t hS hp hQ ha hs hc hk he hη hr J V
    hm hμ hw hΔ h hd hgap hk₀ hi hg hz he' hphys hb₁ ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
