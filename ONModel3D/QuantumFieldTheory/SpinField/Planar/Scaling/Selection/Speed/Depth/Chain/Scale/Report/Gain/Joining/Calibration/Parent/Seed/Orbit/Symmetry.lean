module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Operators
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.ContactLaw

/-! Test the raw contact, ordinary column and paired Gram entry on the very same stationary sample, independently of the universe of the sampling filter. -/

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

open Precision.Seed.Bare.Rooted (paired_widths)
open Start.Transfer.RealArc (column)

variable {x : (Fin r → ℝ) → Table.Map t.frame.Tone} {γ : ℝ → Fin r → ℝ}
    {I : Type uΞ} {l₀ : Filter I} {z : I → ℝ}
    {t J V} {hw : μ.val < θ.val} {hθ : θ.val ≤ 1/10}


universe vΞ

theorem OnArc.resample {hμ : μ.val ≤ 1/10} (h : OnArc.{uΞ} t J V g μ hμ x γ) :
    OnArc.{vΞ} t J V g μ hμ x γ := by
  obtain ⟨h₀,hx,h₁,hy,hδ,hδ',hD,C,hC,A₀,hA,hs⟩ := h
  refine ⟨h₀,hx,h₁,hy,hδ,hδ',hD,C,hC,A₀,hA,?_⟩
  intro I l z hz he
  let a : I → ULift.{uΞ} ℝ := fun i => ULift.up (z i)
  have ha : Tendsto ULift.down (Filter.map a l) (𝓝[≠] (0:ℝ)) := by
    rw [Tendsto,map_map]
    exact hz
  have hb := hs _ _ _ ha (eventually_map.mpr he)
  exact eventually_map.mp hb

open Letter.Period.Magnetic.Initial
open Symmetry.Cube (Preserves)

set_option maxHeartbeats 2300000 in
theorem OnArc.symmetry (h : OnArc.{uΞ} t J V g μ (hw.le.trans hθ) x γ)
    (v : ℝ → Fin r → ℝ)
    (he : ∀ᶠ z in 𝓝 (0:ℝ), (fun j => g j (γ z)) = 0) :
    let E := (paired_widths t J hw hθ h.1 h.2.1).1
    ∀ᶠ z in 𝓝[≠] (0:ℝ),
      let R₀ := Start.Contact.raw t.frame t.result.table μ (t.gain.down ∘ (x ∘ γ)) z
      Place.Invariant t.frame R₀ ∧ Preserves t.frame R₀ ∧
        Turn.Column.uniform X.F (column E t.result.solution v z) ∧
        Seed.Kernel.PairInvariant X.F (Start.Transfer.RealArc.matrix E t.result.solution z) := by
  intro E
  have h₀ : OnArc.{0} t J V g μ (hw.le.trans hθ) x γ := h.resample
  have he' := he.filter_mono (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hp : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := tendsto_id
  filter_upwards [h₀.covariant hp he',h₀.operators (hw := hw) (hθ := hθ) v hp he'] with z hc ht
  exact ⟨hc.1,hc.2,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
