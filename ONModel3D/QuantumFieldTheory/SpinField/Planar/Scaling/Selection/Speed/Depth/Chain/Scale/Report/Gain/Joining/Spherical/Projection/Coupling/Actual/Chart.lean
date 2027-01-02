module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Survey

/-! Choose the physical chart before the pressure parameters. Every
later restriction to a stationary real curve uses this same chart. -/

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

theorem chart (hE : t.gain.Extends a.drift Y μ)
    (ha : ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
      Critical.Interaction.Conformal (V.kernel z) (V.exponent z)) :
    ∃ x, (∀ n, ChartPrint t.gain a.drift Y n μ x) ∧
      Tendsto (localTable t J μ ∘ x) (𝓝 0) (𝓝 X.base) ∧
      ∃ C > (0:ℝ), ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
        ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
          Observed t X (V.kernel z) (V.exponent z) (x z) (localTable t J μ (x z)) b := by
  obtain ⟨x,hx,hr⟩ := hE.charts a.experiment.zero
  refine ⟨x,hx,local_tendsto t J hw ?_,?_⟩
  · rw [← (hx 0).base]
    exact (hx 0).analytic.continuousAt.tendsto
  let Z := {z | (fun j => g j z) = 0}
  have hz : Tendsto id (𝓝[Z] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hs : ∀ᶠ z in 𝓝[Z] 0, (fun j => g j (id z)) = 0 := self_mem_nhdsWithin
  have h₁ := ((hz.eventually ha).and hs).mono fun _ hh => hh.1 hh.2
  obtain ⟨C,hC,hb⟩ := survey t J V hi hg hd hp hw hz hs h₁ (hx 0).analytic (hx 0).base hr
  exact ⟨C,hC,eventually_nhdsWithin_iff.mp hb⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
