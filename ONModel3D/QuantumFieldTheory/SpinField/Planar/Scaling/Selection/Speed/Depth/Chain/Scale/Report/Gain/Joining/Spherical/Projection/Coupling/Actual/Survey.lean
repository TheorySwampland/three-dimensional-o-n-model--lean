module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Observation

/-! Measure the whole stationary family in one chart with constants
uniform on the zero set of the stationary equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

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
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Print (scaled)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Precision.Seed.Bare.Rooted (ChartPrint)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v₀ : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v₀ r}
    {a : StationaryCoordinates v₀.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v₀.estimates s.dynamics.Q) v₀.q s.dynamics.F}
    {α : ℝ} {W : Fields a α}
    {κ₀ : Type} [Fintype κ₀] {F₀ : Frame κ₀} {o₀ : F₀.Tables} {η₀ : Wide}
    (V : Grade.Survey W o₀ η₀)
    {τ : Type} [Fintype τ] {g : τ → (Fin r → ℝ) → ℝ}

variable {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hd : ∀ v, Mark.gram t.frame W.form (D v) = v)
    (hp : t.book.Printed W.form D t.frame Y)
    (hw : μ.val ≤ η.val)

include hi hg hd hp hw

theorem survey {I : Type*} {f : Filter I} {w : I → Fin r → ℝ}
    (hz : Tendsto w f (𝓝 0)) (hs : ∀ᶠ i in f, (fun j => g j (w i)) = 0)
    (ha : ∀ᶠ i in f, Critical.Interaction.Conformal (V.kernel (w i)) (V.exponent (w i)))
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone}
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = t.frame.slice t.gain.sheet μ.width)
    (hr : ∀ i, Grade.Realizes a.drift (scaled t.frame (t.gain.raised Y) μ.val i)
      (fun v => x v i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
      Observed t X (V.kernel (w i)) (V.exponent (w i)) (x (w i))
        (localTable t J μ (x (w i))) b := by
  have ht := hx.continuousAt.tendsto.comp hz
  rw [h₀] at ht
  have hP := Orbit.printed_raw t V hi hg hz hs ha hd hp hx hr
  obtain ⟨C,hC,hb⟩ := samples t J hw ht (V.exponent_limit hz)
    (K := V.kernel ∘ w) (by
      filter_upwards [hs,ha,hz.eventually (V.kernel_continuous hi hg)] with i hs' ha' hc
      exact ⟨V.exchangeable (w i),ha',hc hs'⟩) hP
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hs,hz.eventually (V.signed_kernel hi hg),hz.eventually (V.amplitude hi hg),
    hz.eventually (V.raw_reads hi hg)] with i hi hs' hsign haxis hread
  obtain ⟨b,hk,he,hx',hr',hd'⟩ := hi
  exact ⟨b,observed t V hk he hx' hr' hd' (hsign hs') (haxis hs') (hread hs')⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
