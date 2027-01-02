module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Presentation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Coefficient

/-! Read both the inserted vector and the paired matrix on the physical curve using the common invariant Gram inverse. -/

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

set_option maxHeartbeats 2500000 in
theorem OnArc.operators (h : OnArc.{uΞ} t J V g μ (hw.le.trans hθ) x γ)
    (v : ℝ → Fin r → ℝ) (hz : Tendsto z l₀ (𝓝[≠] 0))
    (he : ∀ᶠ i in l₀, (fun j => g j (γ (z i))) = 0) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let E := (paired_widths t J hw hθ h.1 h.2.1).1
    ∀ᶠ i in l₀,
      Turn.Column.uniform X₀.F (column E t.result.solution v (z i)) ∧
      Seed.Kernel.PairInvariant X₀.F
        (Start.Transfer.RealArc.matrix E t.result.solution (z i)) := by
  intro X₀ E
  let J₀ := J.atWidth t.result.solution.steady μ (hw.le.trans hθ)
  have ht := h.2.1.continuousAt.tendsto
  rw [h.1] at ht
  have hs := Seed.Kernel.observed t J₀
  have hx := (ht.comp (hz.mono_right nhdsWithin_le_nhds)).eventually hs
  have hm := Seed.Kernel.matrix_at E t.result.solution
  have hc := Seed.Kernel.column_at E t.result.solution t.result.spread v
  have hlim := hz.mono_right nhdsWithin_le_nhds
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hsamp⟩ := h
  filter_upwards [hx,hlim.eventually hm,hlim.eventually hc,hsamp I l₀ z hz he]
    with i hi hM hC hp
  obtain ⟨⟨⟨s₁⟩,h₁⟩,_⟩ := hp
  obtain ⟨hd,hf⟩ := hi s₁ h₁
  rw [hC,hM]
  exact ⟨fun g₀ U => Turn.Column.read_fixed (hf (v (z i))) g₀ U,Seed.Kernel.paired t J₀ hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
