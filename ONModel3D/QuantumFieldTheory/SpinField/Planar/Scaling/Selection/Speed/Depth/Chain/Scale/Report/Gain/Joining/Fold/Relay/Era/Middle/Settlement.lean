module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Precision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Absorb the change of exterior after the retained bridge is multiplied by its true inner pairing inverse. Only the original observation depth prices the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Real (exp log)
open scoped Topology

variable {A B σ : ℝ} {C M m j J : ℕ}

def request (C M : ℕ) (B : ℝ) := (M:ℝ)+1+(3*log B+3)*C

theorem shell (hB : 1 ≤ B) (hm : m ≤ J) :
    B^(3*m) ≤ exp (3*log B*J) := by
  have hp := Real.log_nonneg hB
  have hu : B^(3*m) = exp (3*log B*m) := by
    rw [show (3:ℝ)*log B*m = (↑(3*m):ℝ)*log B by push_cast; ring,
      Real.exp_natCast_mul,Real.exp_log (zero_lt_one.trans_le hB)]
  exact hu.trans_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by positivity)))

theorem scalar (hA : 0 ≤ A) (J : ℕ) :
    A+A+(A+A)*exp (2*J) ≤ 4*A*exp (2*J) := by
  have hu : 1 ≤ exp (2*J) := Real.one_le_exp_iff.mpr (by positivity)
  linarith only [le_mul_of_one_le_right hA hu]

theorem settle (κ : Type) [Fintype κ] (hc : 20*(Fintype.card κ:ℝ) ≤ exp j)
    (hJ : J = C*j) (hB : 1 ≤ B) (hm : m ≤ J) (hσ : σ ≤ 1)
    (hP : request C M B ≤ A) :
    let e := exp (-A*j)
    B^(3*m) * (Fintype.card κ * ((e+e+(e+e)*exp (2*J)) * (exp (σ*J)*5))) ≤
      exp (-(M:ℝ)*j) := by
  intro e
  have he : 0 < e := Real.exp_pos _
  have hs : exp (σ*J) ≤ exp J :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hσ)
  calc
    _ ≤ exp (3*log B*J)*(Fintype.card κ*((4*e*exp (2*J))*(exp J*5))) := by
      have hp := zero_le_one.trans hB
      gcongr
      · exact shell hB hm
      exact scalar he.le J
    _ = 20*(Fintype.card κ:ℝ)*exp (3*log B*J)*exp (2*J)*exp J*e := by ring
    _ ≤ exp j*exp (3*log B*J)*exp (2*J)*exp J*e := by gcongr
    _ ≤ _ := by
      unfold e
      rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,hJ,Nat.cast_mul]
      unfold request at hP
      linarith only [mul_le_mul_of_nonneg_right hP (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
