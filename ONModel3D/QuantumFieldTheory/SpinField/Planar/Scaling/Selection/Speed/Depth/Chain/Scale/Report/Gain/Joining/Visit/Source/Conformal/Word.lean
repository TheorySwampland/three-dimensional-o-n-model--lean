module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Transfer

/-! Write an arbitrary separated magnetic word with its individual positive units in both the jet and the real kernel. -/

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

open QFTInfra.Foundation (Point Config)
open Mark (moment)
open Short.Free (Fields)
open Letter.Period.Separated (Quotient project)

variable {n : ℕ} {ξ : Fin r → ℝ} (c : Fin n → Fin 2)
    {x : Config 2 n} (d : Fin n → Spacing)

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def weightedWord (c : Fin n → Fin 2) (x : Config 2 n) (d : Fin n → Spacing) : Family :=
  ⟨n,fun i => .inl (x i,d i,c i)⟩

theorem standard_weighted (hx : Function.Injective x) :
    y.standard (weightedWord c x d) ξ =
      (∏ i, (d i).val^y.exponent ξ) * y.kernel ξ n c x := by
  simp only [standard,Survey.kernel,ite_eq_left hx]
  change (∏ i, ((d i).val/1)^y.exponent ξ) * moment (y.lifted ξ) (raw c x) = _
  simp only [div_one]

open Short (region)

variable (u) (M : ℕ)

theorem jet_weighted (hx : Function.Injective x) :
    moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) (weightedWord c x d) =
      project a.drift M (u.norm M)^n * project a.drift M
        ((∏ i, u.charge M (d i).val) * Selection.Return.Local.Smooth.kernel a M
          (Short.Spin.label u.spectrum u.seed ∘ c) (region x)) := by
  rw [Fields.jet,Fields.read,Short.Free.functional_word,Short.Free.value,
    ite_eq_left (show Function.Injective (locations (weightedWord c x d)) from hx)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
