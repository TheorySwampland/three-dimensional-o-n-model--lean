module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Factor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An inner box leaves room for the one-step posterior tail. Its fractional
radius depends on the order and the prescribed output fraction alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Real

variable {L P N n : ℕ} {c : ℝ}

def finer (L P : ℕ) := L * (2 * (P+1))

theorem finer_pos (h : 0 < L) (P : ℕ) : 0 < finer L P := by unfold finer; positivity

theorem nested (h : 0 < L) (hN : finer L P ≤ N) :
    N / finer L P ≤ N / L ∧ P * (1 + N / finer L P) ≤ N / L := by
  rw [finer,← Nat.div_div_eq_div_mul]
  let m := N / L
  let v := m / (2*(P+1))
  have hm : 2*(P+1) ≤ m := (Nat.le_div_iff_mul_le h).mpr (by
    rw [Nat.mul_comm]
    exact hN)
  have hv : 1 ≤ v := (Nat.le_div_iff_mul_le (by omega : 0 < 2*(P+1))).mpr (by simpa using hm)
  have he : 2*(P+1)*v ≤ m := Nat.mul_div_le m _
  rw [Nat.mul_assoc,Nat.add_mul,one_mul] at he
  change v ≤ m ∧ P*(1+v) ≤ m
  rw [Nat.mul_add,Nat.mul_one]
  have hh : P ≤ P*v := Nat.le_mul_of_pos_right P hv
  omega

theorem divided {e : ℝ} (h : 0 < L) (hN : L ≤ N) (hc : 0 < c)
    (he : e ≤ c / (2*L)) : exp (-(c * (↑(N/L) : ℝ))) ≤ exp (-(e*N)) := by
  have hv : 1 ≤ N/L := (Nat.le_div_iff_mul_le h).mpr (by simpa using hN)
  have h₀ : N ≤ 2*L*(N/L) := by
    have h₁ := Nat.mod_lt N h
    have h₂ := Nat.mod_add_div N L
    have h₃ : L ≤ L*(N/L) := Nat.le_mul_of_pos_right L hv
    rw [Nat.mul_assoc]
    omega
  have hn : (N:ℝ) ≤ 2*L*(↑(N/L):ℝ) := by exact_mod_cast h₀
  refine exp_le_exp.mpr (neg_le_neg ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hn hc.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
