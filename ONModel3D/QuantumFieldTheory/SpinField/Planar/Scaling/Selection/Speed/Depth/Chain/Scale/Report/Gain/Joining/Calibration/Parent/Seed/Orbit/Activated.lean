module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Axis

/-! After the pressure experiment, recover the magnetic observation on the same real chart using every height supplied by the first detector. -/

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
open Equator.Rigid (normalizedKernel)
open Spherical.Moment (generate)

variable {ξ : Wide} {X : Supply κ₁ Q Δ p d u ξ}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀) {τ : Type} [Fintype τ] {g : τ → (Fin s.rank → ℝ) → ℝ}

variable {I : Type uΞ} {l₀ : Filter I} [l₀.NeBot] {z : I → ℝ}
    {P₀ : I → FieldLaw 2} {p₁ : Seminorm ℝ (SpinTest 2)} {C : ℝ}
    {x : (Fin s.rank → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin s.rank → ℝ}

include hS hp hQ ha hs hc hk he hη hr in
theorem measured_for (hm : 0 < μ.val) (hμ : μ.val < η.val)
    (hw : Equator.Rigid.Measured ν S p₀) (hΔ : Δ = Equator.Law.dimension p₀ Q)
    (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hgap : Δ+4*σ < 3/2)
    {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {w : I → Fin s.rank → ℝ} (hlim : Tendsto w l₀ (𝓝 0))
    (he' : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (hphys : ∀ᶠ i in l₀, let G := Reference.line (generate (V.kernel (w i)))
      Reference.Generates G (P₀ i) ∧
      Spherical.Physical Q p₁ C G (P₀ i) (V.kernel (w i)) (V.exponent (w i)))
    (hb₁ : Tendsto ((J.move ∘ x) ∘ w) l₀ (𝓝 (X.atWidth μ (hμ.le.trans hη)).base))
    (ht' : ∀ᶠ i in l₀, Nonempty (Token t (X.atWidth μ (hμ.le.trans hη))
      (J.move (x (w i))) (x (w i)) (V.kernel (w i)) (V.exponent (w i))) ∧
      Spherical.Moment.Signed (V.kernel (w i))) :
    let X₀ := X.atWidth μ (hμ.le.trans hη)
    ∀ᶠ i in l₀, Nonempty (Measured t X₀ h k₀ (J.move (x (w i))) (x (w i)) (P₀ i)
      (V.kernel (w i)) (V.exponent (w i))) := by
  intro X₀
  let G := fun i => Reference.line (generate (V.kernel (w i)))
  have hv : ∀ h k, Grade.Survey.Admits (sp := sp) W s.setup.orthonormalBasis h k L.A (width m) :=
    fun _ _ => L.admits s W hS hp hQ sp.small ha hs hc hk he hη hr hm hμ
  have hB : 1 < width m := by
    rw [he]
    exact one_lt_pow₀ (one_lt_pow₀ (by decide : (1:ℕ) < 3) L.depth.ne') hk.ne'
  obtain ⟨_,_,_,_,hh⟩ := V.axis_data hi hg hlim he' (R := G) hphys hν hS hp hw hQ L.protect hB hv
  obtain ⟨ha₁⟩ := Letter.Packet.Field.Annulus.Symmetry.Physical.sample hν hS hp hQ sp.system
  have hfull : Fusion.Odd.Full (normalizedKernel Q) Δ := by
    rw [hΔ]
    exact (Speed.Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ).2.2
  have hδ : Δ+2*σ ≤ 3 := by linarith only [hgap,h.positive]
  refine measured t V (X := X₀) (G := G) (x := x ∘ w) h hd hδ ha₁ hfull hk₀
    (Spherical.base v hν hS hp hQ) hi hg hlim he' (hphys.mono fun _ h => h.1)
    (hphys.mono fun _ h => h.2) ?_ hh hb₁ (ht'.mono fun _ h => h.1)
  filter_upwards [ht',hphys] with i hi' hp'
  exact hi'.2.law hp'.1

include hS hp hQ ha hs hc hk he hη hr in
theorem activated (hm : 0 < μ.val) (hμ : μ.val < η.val)
    (hw : Equator.Rigid.Measured ν S p₀) (hΔ : Δ = Equator.Law.dimension p₀ Q)
    (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hgap : Δ+4*σ < 3/2)
    {k₀ : ℕ} (hk₀ : 0 < k₀)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin s.rank) (s.coordinates.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hγ : γ 0 = 0) (hγ' : AnalyticAt ℝ γ 0)
    (harc : OnArc.{uΞ} t J V g μ (hμ.le.trans hη) x γ)
    (hz : Tendsto z l₀ (𝓝[≠] 0)) (he' : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0)
    (hphys : ∀ᶠ i in l₀, let b := γ (z i)
      let G := Reference.line (generate (V.kernel b))
      Reference.Generates G (P₀ i) ∧
      Spherical.Physical Q p₁ C G (P₀ i) (V.kernel b) (V.exponent b)) :
    let X₀ := X.atWidth μ (hμ.le.trans hη)
    ∀ᶠ i in l₀, Nonempty (Measured t X₀ h k₀ (J.move (x (γ (z i)))) (x (γ (z i))) (P₀ i)
      (V.kernel (γ (z i))) (V.exponent (γ (z i)))) := by
  intro X₀
  let w := γ ∘ z
  have hz₀ := hz.mono_right nhdsWithin_le_nhds
  have hlim : Tendsto w l₀ (𝓝 0) := by
    have ht₀ := hγ'.continuousAt.tendsto.comp hz₀
    rwa [hγ] at ht₀
  obtain ⟨_,_,hb,hb',_,_,_,C₁,_,A₀,_,hsamp⟩ := harc
  have hb₁ := hb'.continuousAt.tendsto.comp hz₀
  rw [hb] at hb₁
  have ht' := hsamp I l₀ z hz he'
  exact measured_for L s W t hS hp hQ ha hs hc hk he hη hr J V
    hm hμ hw hΔ h hd hgap hk₀ hi hg hlim he' hphys hb₁ (ht'.mono fun _ h => h.1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
