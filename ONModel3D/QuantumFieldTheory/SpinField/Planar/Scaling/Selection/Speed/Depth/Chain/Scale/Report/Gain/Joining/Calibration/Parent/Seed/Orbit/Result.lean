module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Pair

/-! Read the magnetic leading term after reflection positivity using only the finite signed color symmetry. -/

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

variable [l₀.NeBot]

theorem measured
    {ν : Collision.State} (h : Supply.Gap σ Q Δ d) (hd : 3 ≤ d) (hδ : Δ+2*σ ≤ 3)
    (ha : Sample ν (normalizedKernel Q)) (hf : Fusion.Odd.Full (normalizedKernel Q) Δ)
    (hk : 0 < k) (hQ : Spherical.Base (normalizedLaw Q))
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto w l₀ (𝓝 0))
    (he : ∀ᶠ i in l₀, (fun j => g j (w i)) = 0)
    (hP : ∀ᶠ i in l₀, Reference.Generates (G i) (P₀ i))
    (hW : ∀ᶠ i in l₀, Spherical.Physical Q p₀ C (G i) (P₀ i) (V.kernel (w i)) (V.exponent (w i)))
    (ho : ∀ᶠ i in l₀, Spherical.SignedLaw (P₀ i))
    (hh : Spherical.Heights l₀ (V.kernel ∘ w) (V.exponent ∘ w) Q Δ)
    {x : I → Table.Map t.frame.Tone} {b : I → Table.Map X.F.Tone}
    (hb : Tendsto b l₀ (𝓝 X.base))
    (ht : ∀ᶠ i in l₀, Nonempty (Token t X (b i) (x i) (V.kernel (w i)) (V.exponent (w i)))) :
    ∀ᶠ i in l₀, Nonempty (Measured t X h k (b i) (x i) (P₀ i)
      (V.kernel (w i)) (V.exponent (w i))) := by
  have hs := (hW.and hP).mono fun _ hw => (Spherical.realized hw.1 hQ hw.2).2
  have hc := Spherical.arbitrary sp (P := P₀) hs (V.exponent_limit hz) (V.kernel_limit hz) hh
  have hu : ∀ᶠ i in l₀, Critical.Interaction.UnitTwoPoint (V.kernel (w i)) (V.exponent (w i)) := by
    filter_upwards [hW,ho,hz.eventually (V.amplitude hi hg),he] with i h₁ h₂ h₃ h₄
    exact Spherical.Projection.Coupling.Tower.twoPoint h₁ h₂ (h₃ h₄)
  have hr := X.observed_along sp h hd hδ ha hf hk hc hs hu hb (V.exponent_limit hz)
  filter_upwards [hr,hs,ht,hz.eventually (V.signed_kernel hi hg),he] with i hr' hs' ht' hx he'
  obtain ⟨v⟩ := ht'
  have hsign := hx he'
  exact ⟨⟨v,hs',hsign,hr' v.stamp (v.real hsign)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
