module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Calibration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Calibration

/-! The ordinary part of the projected centered packet has exactly the
physical band coordinates of the original orthonormal cubic frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference MvPowerSeries
open Reference.Action.Series (term evaluate evaluate_coeff)
open Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he 3}
    (p : Projection z) (w : Letter.Period.Neutral s)

def ordinary (j : Fin r) : regular v.fixed :=
  ∑ i, constantCoeff (p.row i (w.centered j)) • term 0 (z.column i)

theorem ordinary_fixed (j : Fin r) : atEnergy 3 v (p.ordinary w j) = p.ordinary w j := by
  simp only [ordinary,map_sum,map_smul,z.base]

private theorem column_read (i k : EnergyIndex v 3) :
    energyReadings he (term 0 (z.column k)) i = if i = k then 1 else 0 := by
  change Letter.Packet.row (energyReadings (d := 3) he) i (term 0 (z.column k)) = _
  rw [← evaluate_coeff,z.normal]
  split <;> simp

theorem ordinary_top (j : Fin r) (i : EnergyIndex v 3) :
    energyReadings he (p.ordinary w j) i = ⟪s.vector j,modeVector v i.val⟫ := by
  rw [ordinary,map_sum,Finset.sum_apply]
  simp [map_smul,column_read,mul_ite,centered_base]

theorem ordinary_read (j : Fin r) (i : ModeIndex Q Δ) :
    readings he (p.ordinary w j) i = ⟪s.vector j,modeVector v i⟫ := by
  by_cases hi : modeDegree v i = 3
  · exact ordinary_top p w j ⟨i,hi⟩
  rw [lower_mode_orthogonal (s := s) j i hi]
  have hw : (1:ℝ) < width m := one_lt_two.trans v.wide
  have hr := readings_atEnergy (d := 3) he (p.ordinary w j) i
  rw [ordinary_fixed] at hr
  have hp : 1 < (width m:ℝ)^(3-modeDegree v i) :=
    Real.one_lt_rpow hw (sub_pos.mpr (lt_of_le_of_ne (modeDegree_range v i).2 hi))
  by_contra hn
  have hm : (1:ℝ) * readings he (p.ordinary w j) i =
      (width m:ℝ)^(3-modeDegree v i) * readings he (p.ordinary w j) i := by
    rw [one_mul,← hr]
  exact hp.ne' (mul_right_cancel₀ hn hm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
