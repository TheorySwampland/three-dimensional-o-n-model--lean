module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Chain

/-! The actual masked tagged channel has summable adjacent
probability changes as functions of the common hidden field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory NonGaussian Filter Stress Critical
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {μ : FieldLaw 2} {c : Spacing} {Δ : ℝ}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {ψ : RealTest} {e : Tag.Gain} {ε d freq z t : ℝ} {g : J → RealTest}
    {h : Tag.Fits ν ε f R e d}

theorem masked (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hl : (Meet.Restart.joint hν S p μ c).NeBot) (hψ : Stair.Interior ψ)
    (ha : Omit.Adjacent h ψ freq g m z t (Meet.Restart.joint hν S p μ c)) :
    let K := Omit.channel ψ f R e freq g m z t
    let U := reader h ψ freq
    ∀ a, Summable fun n : ℕ =>
      ∫ ω, |(((Sensor.step Δ K)^[n+2] U).law ω).mass a -
        (((Sensor.step Δ K)^[n+1] U).law ω).mass a|
        ∂(μ.map (fun ω => c.val • ω)).toMeasure := by
  intro K U a
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun ω => abs_nonneg _)
    (fun n => adjacent hν hS hp hμ hΔ hl (K := K) Omit.interior (tight h freq hψ)
      (regular h ψ freq) n a (allowance n) ?_) summable_allowance
  simp only [report,K,Omit.rule,original hν hS h hψ]
  exact ha n 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
