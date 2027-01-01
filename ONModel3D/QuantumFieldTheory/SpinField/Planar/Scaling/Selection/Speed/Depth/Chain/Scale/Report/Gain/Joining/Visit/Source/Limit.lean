module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Bound.Limit

/-! Weak convergence and the identity at the center use the same compact moment densities. -/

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
    {I : Type} {l : Filter I} {z : I → (Fin r → ℝ)} {P : I → FieldLaw 2}

open NonGaussian MeasureTheory Equator.Rigid
open Speed.Depth.Chain.Scale.Report.Gain.Joining
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (compact_limit center)

variable {ν : Collision.State} {S : LatticeFamily} {φ : RealTest}
    {d : ℝ} {R : I → Reference.Source} {p : Seminorm ℝ (SpinTest 2)} {C : ℝ}

theorem centered {μ : FieldLaw 2} {L : Reference.Source}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν S φ)
    (he : Reference.Generates L μ) (h : RepresentsCompactMoments μ (y.kernel 0)) :
    μ = normalizedLaw Q := by
  rw [y.kernel_zero] at h
  exact center hν hS hf hQ v.system.moments he h

theorem weak_limit [l.IsCountablyGenerated]
    (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : Tendsto z l (𝓝 0))
    (hs : ∀ᶠ i in l, (fun j => g j (z i)) = 0)
    (ha : ∀ᶠ i in l, Reference.Generates (R i) (P i) ∧
      Spherical.Physical Q p C (R i) (P i) (y.kernel (z i)) (y.exponent (z i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν S φ)
    (hΔ : 0 < Δ) (hd : Δ < d) (hw : Initial.Admissible F η d) :
    Tendsto P l (𝓝 (normalizedLaw Q)) := by
  obtain ⟨L,hL⟩ := Packet.generates hν hS hf hQ
  have hp := ((hz.eventually (y.priced_at hi hg hΔ hd)).and hs).mono
    (fun i he => he.1 he.2)
  exact compact_limit (k := y.kernel ∘ z) (δ := y.exponent ∘ z)
    hL v.system.moments ha (y.compact_diagonal hw hz hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
