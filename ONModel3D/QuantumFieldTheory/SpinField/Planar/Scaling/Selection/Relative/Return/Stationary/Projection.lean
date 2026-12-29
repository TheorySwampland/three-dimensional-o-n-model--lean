module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build

/-! A stationary center projection converts the full Jacobian
identity into an intertwiner for the measured period increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_read)

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {P : Pattern A → MvPowerSeries ι ℝ}
    {q : Letters A} {G : ι → MvPowerSeries ι ℝ}

namespace StationaryCoordinates

variable (s : StationaryCoordinates K b P q G) (M : ℕ)

/-- Multiply the old-coordinate projection by the derivative of the
inverse detector change to obtain columns in detector coordinates. -/
def centerFrame (C : Matrix ι ι (QuotientRing ι s.drift M)) : Matrix ι ι (QuotientRing ι s.drift M) :=
  C * derivative s.drift M s.inverse

theorem centerFrame_intertwines {C U : Matrix ι ι (QuotientRing ι s.drift M)}
    (h : C * jacobian s.drift M (step G) s.inverse = (1+U)*C) :
    s.centerFrame M C * derivative s.drift M s.drift = U * s.centerFrame M C := by
  have he : s.centerFrame M C * (1+derivative s.drift M s.drift) =
      (1+U)*s.centerFrame M C := by
    unfold centerFrame
    rw [mul_assoc C, s.linearization M, ← mul_assoc C, h, mul_assoc]
  simp only [mul_add,mul_one,add_mul,one_mul] at he
  exact add_left_cancel he

theorem centerFrame_project {C U : Matrix ι ι (QuotientRing ι s.drift M)}
    (h : C * jacobian s.drift M (step G) s.inverse = (1+U)*C) :
    let π := (Separated.project s.drift M).toRingHom.mapMatrix
    π (s.centerFrame M C) * Separated.differential s.drift M =
      π U * π (s.centerFrame M C) := by
  intro π
  have he := congrArg π (s.centerFrame_intertwines M h)
  have hπ : π (derivative s.drift M s.drift) = Separated.differential s.drift M := by
    ext i j
    rfl
  rw [← hπ]
  simpa only [map_mul] using he

theorem inverse_derivative_base :
    (residue s.drift M s.experiment.zero).toRingHom.mapMatrix (derivative s.drift M s.inverse) = 1 := by
  ext i j
  change residue s.drift M s.experiment.zero
    (_root_.UniqueCFT.Rigidity.Arc.QuotientRing.read s.drift M (pderiv j (s.inverse i))) =
      (1 : Matrix ι ι ℝ) i j
  rw [residue_read,← first_read,s.tangent,Matrix.one_apply]

theorem centerFrame_base (C : Matrix ι ι (QuotientRing ι s.drift M)) :
    (residue s.drift M s.experiment.zero).toRingHom.mapMatrix (s.centerFrame M C) =
      (residue s.drift M s.experiment.zero).toRingHom.mapMatrix C := by
  rw [centerFrame,map_mul,s.inverse_derivative_base, mul_one]

theorem centerFrame_project_base (C : Matrix ι ι (QuotientRing ι s.drift M))
    (hC : (residue s.drift M s.experiment.zero).toRingHom.mapMatrix C = 1) :
    (Separated.residue s.experiment.zero).toRingHom.mapMatrix
      ((Separated.project s.drift M).toRingHom.mapMatrix (s.centerFrame M C)) = 1 := by
  ext i j
  have he := congrArg (fun a : Matrix ι ι ℝ => a i j) ((s.centerFrame_base M C).trans hC)
  change Separated.residue s.experiment.zero
    (Separated.project s.drift M (s.centerFrame M C i j)) = (1 : Matrix ι ι ℝ) i j
  rw [Separated.residue_project]
  exact he

end StationaryCoordinates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
