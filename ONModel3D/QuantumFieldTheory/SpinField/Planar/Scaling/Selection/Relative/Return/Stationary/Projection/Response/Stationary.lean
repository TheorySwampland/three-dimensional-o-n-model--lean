module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response.Quotient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Identity

/-! On the common stationary algebra, a packet tangent can be replaced
in the full or omitted posterior response by any column with the same
real root-gradient readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (gradient)
open Packet.Field Module

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem packet_stationary_response (M : ℕ) (j : Fin r)
    (w : Series (Fin r) ↥(v.U.Sym v.fixed))
    (hw : ∀ L : Dual ℝ (regular v.fixed),
      a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) w) =
        a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (packetTangent s j)))
    {S : ℕ → Finset Site} {T : (Fin r →₀ ℕ) → End ℝ (regular v.fixed)}
    (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    (hT : Predicts (weight_box v.estimates s.dynamics.potential s.dynamics.initial) S T)
    (f : regular v.fixed) (L : Dual ℝ (regular v.fixed)) :
    a.eval M (evaluate L (summedResponse v.screen v.homogeneous hS hT f
      (linear (v.U.I v.fixed) w))) =
      a.eval M (evaluate L (seriesPartial j (ofFn fun b => T b f))) := by
  rw [← summedResponse_partial v.screen v.homogeneous hS hT f j,packet_partial_potential s j]
  apply summedResponse_read_eq v.screen v.homogeneous hS hT
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) f
    (a.eval M) (a.eval_tail M) j
  intro l
  rw [evaluate_linear,evaluate_linear]
  exact hw l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
