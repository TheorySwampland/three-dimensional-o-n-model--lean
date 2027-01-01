module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical

/-! All source readings on the stationary locus use the same field, exponent and kernel as the height survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data Heights KernelBound)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}
    {I : Type*} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open NonGaussian MeasureTheory
open Equator.Rigid (Measured normalizedKernel)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Speed.Depth.Chain.Scale.Report.Gain.Joining

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {φ : RealTest}
    {sp : Spectrum Q Δ} {d : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {B : ℕ} {L : ℝ} {R : I → Reference.Source} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

set_option maxHeartbeats 1800000 in
theorem axis_data (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Reference.Generates (R i) (P i) ∧
      Spherical.Physical Q p C (R i) (P i) (y.kernel (z i)) (y.exponent (z i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : φ ≠ 0)
    (hw : Measured ν S φ) (hQ : Q ∈ clusterLaws ν S φ)
    (hL : 4096 ≤ L) (hB : 1 < B) (hv : ∀ h k, Admits (sp := sp) u d h k L B) :
    (∀ᶠ i in l, Data (P i) (y.kernel (z i)) (y.exponent (z i))) ∧
    Tendsto (y.exponent ∘ z) l (𝓝 Δ) ∧
    Spherical.PointLimit l (y.kernel ∘ z) (normalizedKernel Q) ∧
    KernelBound l (y.kernel ∘ z) ∧ Heights l (y.kernel ∘ z) (y.exponent ∘ z) Q Δ := by
  have hb := Spherical.base v hν hS hf hQ
  have h₁ := ha.mono fun i he => (Spherical.realized he.2 hb he.1).2
  have h₂ := half_pos Mobius.Table.unit_pos
  exact ⟨h₁,y.exponent_limit hz,y.kernel_limit hz,y.kernel_bound hi hg hz hs,
    y.heights hi hg hz hs h₁ hν hS hf hw hQ hL (half_pos h₂) (half_lt_self h₂)
      le_rfl hB (hv _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
