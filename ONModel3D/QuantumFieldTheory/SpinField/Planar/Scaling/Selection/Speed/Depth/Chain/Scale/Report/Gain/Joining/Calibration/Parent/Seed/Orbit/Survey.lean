module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signal.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Base

/-! Fix one chart from the free boundary cluster law before the order, curve, observation width and physical sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Critical.Interaction (OrthogonalLaw Kernel)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedLaw normalizedKernel)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint)
open QFTInfra.Foundation Stress NonGaussian

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {g : τ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l₀ : Filter I} {w : I → Fin r → ℝ}
    {P₀ : I → FieldLaw 2} {G : I → Reference.Source}
    {p₀ : Seminorm ℝ (SpinTest 2)} {C : ℝ}

local notation "R" => MvPowerSeries (Fin r) ℝ

theorem survey {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hψ : ψ ≠ 0)
    (hQ : Q ∈ clusterLaws ν S ψ) (hm : Equator.Rigid.Measured ν S ψ)
    (hΔ : Δ = Equator.Law.dimension ψ Q)
    (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hs : Δ+4*σ < 3/2)
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    {Y : Flow.Family → R} {D : Module.End R (κ → R)}
    (hD : ∀ v, Mark.gram t.frame W.form (D v) = v)
    (hp : t.book.Printed W.form D t.frame Y) (hE : t.gain.Extends a.drift Y η) :
    ∃ x, (∀ n, ChartPrint t.gain a.drift Y n η x) ∧
    ∀ γ : ℝ → Fin r → ℝ, γ 0 = 0 → AnalyticAt ℝ γ 0 →
      (x ∘ γ) 0 = t.frame.slice t.gain.sheet η.width ∧ AnalyticAt ℝ (x ∘ γ) 0 ∧
    ∀ (μ : Wide) (_ : η.val ≤ μ.val) (hμ : μ.val ≤ 1/10),
      let X₀ := X.atWidth μ hμ
      let y₀ := X.F.widen η.val μ.val ∘ (J.move ∘ (x ∘ γ))
      y₀ 0 = X₀.base ∧ AnalyticAt ℝ y₀ 0 ∧
    ∀ (k : ℕ) (_ : 0 < k) (I : Type*) (l₀ : Filter I) [l₀.NeBot]
      (z : I → ℝ) (P₀ : I → FieldLaw 2) (G : I → Reference.Source)
      (p₀ : Seminorm ℝ (SpinTest 2)) (C : ℝ),
      Tendsto z l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) →
      (∀ᶠ i in l₀, Reference.Generates (G i) (P₀ i)) →
      (∀ᶠ i in l₀, Spherical.Physical Q p₀ C (G i) (P₀ i)
        (V.kernel (γ (z i))) (V.exponent (γ (z i)))) →
      (∀ᶠ i in l₀, OrthogonalLaw (P₀ i)) →
      Spherical.Heights l₀ (V.kernel ∘ (γ ∘ z)) (V.exponent ∘ (γ ∘ z)) Q Δ →
      ∀ᶠ i in l₀, Nonempty (Reading t X₀ h k (y₀ (z i)) η ((x ∘ γ) (z i))
        (P₀ i) (V.kernel (γ (z i))) (V.exponent (γ (z i)))) := by
  obtain ⟨ha⟩ := Letter.Packet.Field.Annulus.Symmetry.Physical.sample hν hS hψ hQ sp.system
  have hf : Fusion.Odd.Full (normalizedKernel Q) Δ := by
    rw [hΔ]
    exact (Speed.Depth.Radial.Magnetic.Spin.measured hν hS hψ hm hQ).2.2
  have hB := Spherical.base v₀ hν hS hψ hQ
  have hδ : Δ+2*σ ≤ 3 := by linarith only [hs,h.positive]
  obtain ⟨x,hx,hr⟩ := hE.charts a.experiment.zero
  refine ⟨x,hx,?_⟩
  intro γ hγ hay
  have h₀ : (x ∘ γ) 0 = t.frame.slice t.gain.sheet η.width := by
    rw [Function.comp_apply,hγ,(hx 0).base]
  have hc := (hx 0).analytic.comp_of_eq hay hγ
  refine ⟨h₀,hc,?_⟩
  intro μ hw hμ X₀ y₀
  refine ⟨?_,((X.F.widen η.val μ.val).analyticAt _).comp ((J.move.analyticAt _).comp hc),?_⟩
  · change X.F.widen η.val μ.val (J.move ((x ∘ γ) 0)) = X₀.base
    rw [h₀,J.initial]
    exact X.F.slice_widen X.stable η μ hw
  intro k hk I l₀ _ z P₀ G p₀ C hz he hP hW ho hh
  have hz' : Tendsto (γ ∘ z) l₀ (𝓝 0) := by
    have hu := hay.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
    rwa [hγ] at hu
  exact observed t J V hw hμ h hd hδ ha hf hk hB hi hg hz' he hP hW ho hh
    hD hp (hx 0).analytic (hx 0).base hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
