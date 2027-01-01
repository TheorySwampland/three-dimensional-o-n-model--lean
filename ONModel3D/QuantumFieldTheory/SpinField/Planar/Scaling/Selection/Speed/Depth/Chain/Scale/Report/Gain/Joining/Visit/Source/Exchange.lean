module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Permutation

/-! Commutativity of the marked word and the zero collision convention give joint exchangeability. -/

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
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (Exchangeable)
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

theorem exchangeable (z : Fin r → ℝ) : Exchangeable (y.kernel z) := by
  intro n σ c x
  by_cases hx : Function.Injective x
  · simp only [kernel,ite_eq_left (hx.comp σ.injective),ite_eq_left hx]
    exact congrArg (y.lifted z) (Equiv.prod_comp σ fun i => Mark.token ℝ ((raw c x).2 i).pin)
  have he : ¬ Function.Injective (x ∘ σ) := by
    intro h
    apply hx
    have hv := h.comp σ.symm.injective
    rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at hv
    exact hv
  simp only [kernel,ite_eq_right hx,ite_eq_right he,Equator.Rigid.normalizedKernel,
    Equator.Magnetic.kernel,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
