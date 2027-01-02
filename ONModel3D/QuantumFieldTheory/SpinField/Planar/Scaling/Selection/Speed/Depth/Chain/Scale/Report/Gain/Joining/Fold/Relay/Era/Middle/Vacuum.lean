module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Radius
import Mathlib.Tactic.Ring

/-! Subtract the entire exterior expectation in the original law. No normalization of its higher vacuum coefficients is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open WordJet PowerSeries Finset TreeJet
open Real (exp)
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I] {k j : ℕ} {δ η H σ : ℝ}

def remove (Q : Model Ω) (O : Ω → Direction) := O - fun _ => Q.law O

def offset (Q : Model Ω) (T : Kernel Ω I) (v : I → Direction) :=
  v - fun _ => Q.law (report T v)

theorem removed (Q : Model Ω) (T : Kernel Ω I) (v : I → Direction) :
    report T (offset Q T v) = remove Q (report T v) := by
  rw [offset,Lag.Puncture.Condition.report_sub,remove]
  congr 1
  funext a
  simp only [report,← sum_mul,← map_sum,T.total,map_one,one_mul]

theorem subtract (Q : Model Ω) (O Y : Ω → Direction) :
    Q.law (remove Q O * Y) = Q.law (O*Y) - Q.law O * Q.law Y := by
  rw [remove,sub_mul,Truncate.subtract,mul_comm (Q.law O),← Q.law_mul,
    mul_comm (fun _ => Q.law O)]
  rfl

theorem unchanged (Q : Model Ω) (O Y : Ω → Direction) :
    Q.law (remove Q O * Relay.center Q Y) = Q.law (O * Relay.center Q Y) := by
  rw [subtract,center_vacuum,mul_zero,sub_zero]

variable {Q : Model Ω} {T : Kernel Ω I} {v : I → Direction}

theorem charge_le {r : ℝ} (hv : ∀ i, testNorm k r (v i) ≤ H) :
    Q.fare T k r v ≤ H := by
  refine (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (hv i) (Q.charge_nonneg T i)).trans_eq ?_
  rw [← sum_mul,Q.charge_total,one_mul]

theorem offset_bound (hσ : 0 < σ) (hH : 0 ≤ H) (hv : ∀ i, testNorm k 1 (v i) ≤ H)
    (hf : Q.Faithful T k (Arm.test σ k j) δ η) (hd : 0 ≤ δ) (he : η ≤ 1) (i : I) :
    testNorm k 1 (offset Q T v i) ≤ (3+δ)*H*exp (σ*j) := by
  have hr (z) := (TreeJet.norm_scale (Real.exp_pos _).le
    (TreeJet.test_le hσ k j) k (v z)).trans (hv z)
  have ha := (hf.bound v hH hr).trans (add_le_add
    (mul_le_mul_of_nonneg_left (charge_le hr) (add_nonneg zero_le_one hd))
    (mul_le_mul_of_nonneg_right he hH))
  have hb := (Expense.restore hσ k j (Q.law (report T v))).trans
    (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le)
  have hp : H ≤ exp (σ*j)*H := le_mul_of_one_le_left hH
    (Real.one_le_exp_iff.mpr (mul_nonneg hσ.le (Nat.cast_nonneg _)))
  exact (map_sub_le_add (testNorm k 1) (v i) _).trans
    ((add_le_add ((hv i).trans hp) hb).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
