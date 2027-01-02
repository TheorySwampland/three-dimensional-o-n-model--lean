module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldChart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel

/-! Keep all finite readings on one chart. Every real pullback has one analytic inverse and a uniform pair of bounds for its sampled kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

universe uΞ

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
open Precision.Seed.Bare.Rooted (ChartPrint FieldChart FieldPrint)
open QFTInfra.Foundation Stress

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α} {σ : ℝ} {k : ℕ}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} {g : τ → (Fin r → ℝ) → ℝ}

local notation "R" => MvPowerSeries (Fin r) ℝ

open Spherical.Moment (Signed)

def OnArc (g : τ → (Fin r → ℝ) → ℝ) (μ : Wide) (hμ : μ.val ≤ 1/10)
    (x : (Fin r → ℝ) → Table.Map t.frame.Tone) (γ : ℝ → Fin r → ℝ) : Prop :=
  let X₀ := X.atWidth μ hμ
  let f := x ∘ γ
  let y₀ := J.move ∘ f
  let δ := V.exponent ∘ γ
  let K := V.kernel ∘ γ
  let D := inverse X₀ ∘ y₀
  f 0 = t.frame.slice t.gain.sheet μ.width ∧ AnalyticAt ℝ f 0 ∧
    y₀ 0 = X₀.base ∧ AnalyticAt ℝ y₀ 0 ∧
    δ 0 = Δ ∧ AnalyticAt ℝ δ 0 ∧ AnalyticAt ℝ D 0 ∧
    ∃ C > (0:ℝ), ∃ A₀ > (0:ℝ),
    ∀ (I : Type uΞ) (l₀ : Filter I) (z : I → ℝ), Tendsto z l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) →
      ∀ᶠ i in l₀,
        (Nonempty (Token t X₀ (y₀ (z i)) (f (z i)) (K (z i)) (δ (z i))) ∧ Signed (K (z i))) ∧
        ∃ p : Grade.Raw t.gain t.book μ C A₀ Δ,
        ∃ T : High.Interpret.Stamp X₀.h X₀.m.a X₀.o (y₀ (z i)),
          p.δ = δ (z i) ∧ p.x = f (z i) ∧ p.D = (D (z i)).toLinearMap ∧
          p.K = K (z i) ∧ T.b = t.book ∧ T.L = p.L ∧ T.D = p.D

def Presented (D : Module.End R (κ → R)) (Y : Flow.Family → R)
    (g : τ → (Fin r → ℝ) → ℝ) (μ : Wide) (hμ : μ.val ≤ 1/10) : Prop :=
  ∃ x, (∀ n, FieldChart t J W D Y n μ x) ∧
    ∀ γ : ℝ → Fin r → ℝ, γ 0 = 0 → AnalyticAt ℝ γ 0 → OnArc.{uΞ} t J V g μ hμ x γ

theorem onArc {μ : Wide} (hμ : μ.val ≤ 1/10)
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    (hγ : γ 0 = 0) (ha : AnalyticAt ℝ γ 0)
    (h₀ : (x ∘ γ) 0 = t.frame.slice t.gain.sheet μ.width)
    (hx : AnalyticAt ℝ (x ∘ γ) 0)
    (hc : (J.move ∘ (x ∘ γ)) 0 = (X.atWidth μ hμ).base)
    (hc' : AnalyticAt ℝ (J.move ∘ (x ∘ γ)) 0)
    (ht : ∀ (I : Type uΞ) (l₀ : Filter I) (z : I → ℝ), Tendsto z l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) →
      ∀ᶠ i in l₀,
        Nonempty (Token t (X.atWidth μ hμ) ((J.move ∘ (x ∘ γ)) (z i)) ((x ∘ γ) (z i))
          (V.kernel (γ (z i))) (V.exponent (γ (z i)))) ∧ Signed (V.kernel (γ (z i)))) :
    OnArc.{uΞ} t J V g μ hμ x γ := by
  have hd : (V.exponent ∘ γ) 0 = Δ := by rw [Function.comp_apply,hγ,V.at_zero]
  have he := V.analytic_height.comp_of_eq ha hγ
  obtain ⟨hD,C,hC,A₀,hA,hr⟩ := raw_sample.{uΞ} t (X := X.atWidth μ hμ) h₀ hx hc hc' hd he
  refine ⟨h₀,hx,hc,hc',hd,he,hD,C,hC,A₀,hA,?_⟩
  intro I l₀ z hz h
  have hp := ht I l₀ z hz h
  exact hp.and (hr I l₀ z (V.kernel ∘ (γ ∘ z)) hz (hp.mono fun _ h => h.1))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
