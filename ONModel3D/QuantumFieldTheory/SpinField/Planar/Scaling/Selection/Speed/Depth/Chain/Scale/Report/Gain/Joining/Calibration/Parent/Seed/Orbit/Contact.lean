module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Print

/-! Read the untruncated series from the stationary kernel before constructing any new field law. -/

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
open QFTInfra.Foundation Stress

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

theorem printed_raw
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto w l₀ (𝓝 0))
    (hs : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (ha : ∀ᶠ i in l₀, Critical.Interaction.Conformal (V.kernel (w i)) (V.exponent (w i)))
    {Y : Flow.Family → R} {D : Module.End R (κ → R)}
    (hd : ∀ v, Mark.gram t.frame W.form (D v) = v)
    (hp : t.book.Printed W.form D t.frame Y)
    {x : (Fin r → ℝ) → Table.Map t.frame.Tone} (hx : AnalyticAt ℝ x 0)
    (hr : ∀ i, Grade.Realizes a.drift (scaled t.frame (t.gain.raised Y) η.val i)
      (fun v => x v i)) :
    ∀ᶠ i in l₀, let F := Grade.law (V.kernel (w i)) (V.exponent (w i))
      ∃ U : Module.End ℝ (κ → ℝ), (∀ c, Mark.gram t.frame F (U c) = c) ∧
        t.book.Printed F U t.frame (t.gain.actual η (x (w i))) := by
  have hu := V.unit t.result.valid t.result.control.unit
  have hm := V.physical.printed_on (η := η) t.gain hu hd hp hi hg a.experiment.zero hx hr
    t.result.valid.fit
  filter_upwards [hs,ha,hz.eventually (V.raw_reads hi hg),hz.eventually hm] with i hs' ha' hr' hm'
  have he := hr' hs'
  have hL := he.raw_law_eq (V.exchangeable (w i))
  have hp' := hm' hs' (by rw [hL]; exact Grade.Raw.law_similar (V.exchangeable (w i)) ha')
    (by rw [hL]; exact he.empty)
  rw [hL] at hp'
  exact ⟨_,hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
