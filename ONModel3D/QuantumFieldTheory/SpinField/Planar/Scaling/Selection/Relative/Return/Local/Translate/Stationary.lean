module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! After evaluation in the stationary algebra, the reverse equation
holds for arbitrary formal inputs and transports coarse shifts. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical MvPowerSeries Reference.Action Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates atRoot_step)
open Letter (step_zero)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reference.LocalTest (regular)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r) (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem stationary_reverse_series (M : ℕ) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (Letter.Center.reading s.dynamics.Q x) =
      a.eval M (Letter.Center.reading s.dynamics.Q
        (backward s.dynamics.b (s.dynamics.T s.dynamics.potential) x)) := by
  have he := s.dynamics.graph.zero
  have hb := s.dynamics.center
  have hi := s.dynamics.right
  have h := Series.reverse (step_zero he) hb hi (s.dynamics.law.reverse he hb hi) x
  rw [h]
  exact atRoot_step a.experiment.zero he a.centered a.conjugacy M _

theorem stationary_translate_step (M : ℕ) (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (Letter.Center.reading s.dynamics.Q
      (linear (shiftMap v.fixed v.homogeneous (width m • u)) x)) =
    a.eval M (Letter.Center.reading s.dynamics.Q (linear (shiftMap v.fixed v.homogeneous u)
      (backward s.dynamics.b (s.dynamics.T s.dynamics.potential) x))) := by
  rw [stationary_reverse_series s a M (linear (shiftMap v.fixed v.homogeneous (width m • u)) x),
    backward_translate s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
