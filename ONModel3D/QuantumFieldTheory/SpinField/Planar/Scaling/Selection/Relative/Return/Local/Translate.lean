module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Translation

/-! The graded posterior of the actual root potential transports a
fine shift by one block to the matching coarse shift. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical MvPowerSeries Reference.Action Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Meet.Restart.Layer (shiftMap shift_mean)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reference.LocalTest (regular)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Setup v r)

theorem posterior_translate (u : Site) (d : Fin r →₀ ℕ) (x : regular v.fixed) :
    s.dynamics.T s.dynamics.potential d (shiftMap v.fixed v.homogeneous (width m • u) x) =
      shiftMap v.fixed v.homogeneous u (s.dynamics.T s.dynamics.potential d x) :=
  (s.dynamics.posterior _ s.dynamics.initial).translate v.screen v.homogeneous u x d

theorem posterior_translate_series (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    lift (s.dynamics.T s.dynamics.potential)
      (linear (shiftMap v.fixed v.homogeneous (width m • u)) x) =
    linear (shiftMap v.fixed v.homogeneous u) (lift (s.dynamics.T s.dynamics.potential) x) := by
  apply Series.ext
  intro d
  simp only [lift_term,term_linear,map_sum,posterior_translate s]

theorem backward_translate (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    backward s.dynamics.b (s.dynamics.T s.dynamics.potential)
      (linear (shiftMap v.fixed v.homogeneous (width m • u)) x) =
    linear (shiftMap v.fixed v.homogeneous u)
      (backward s.dynamics.b (s.dynamics.T s.dynamics.potential) x) := by
  change change s.dynamics.b (lift (s.dynamics.T s.dynamics.potential)
    (linear (shiftMap v.fixed v.homogeneous (width m • u)) x)) =
    linear (shiftMap v.fixed v.homogeneous u)
      (change s.dynamics.b (lift (s.dynamics.T s.dynamics.potential) x))
  rw [posterior_translate_series s]
  apply Series.ext
  intro d
  simp only [change,AddMonoidHom.coe_mk,ZeroHom.coe_mk,term_ofFn,term_linear,map_sum,map_smul]

theorem reading_shift_constant (u : Site) (x : Series (Fin r) (regular v.fixed)) :
    constantCoeff (Letter.Center.reading s.dynamics.Q (linear (shiftMap v.fixed v.homogeneous u) x)) =
      constantCoeff (Letter.Center.reading s.dynamics.Q x) := by
  simp only [← coeff_zero_eq_constantCoeff_apply,Letter.Center.reading,value_coeff,
    Finsupp.antidiagonal_zero,Finset.sum_singleton,term_linear,s.dynamics.law.initial,shift_mean]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
