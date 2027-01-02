module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Gather
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Axis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Budget the entire template with a fixed cardinality bound while retaining a freely chosen terminal precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Locality (Packed)
open scoped Classical Topology

variable {A I : Type} [Fintype A] [Fintype I]
    {m j n N k : ℕ} {S : Finset Site} {D : Set Site}
    {K : Channel (width m) A} {Q : Model (↥S → A)}
    {B E W r : ℝ}

variable {t q : ℕ} {H M ε : ℝ} {F : (↥S → A) → Direction}

def price (H : ℝ) (q : ℕ) : ℝ := H*q

def ask (H : ℝ) (q : ℕ) (M : ℝ) : ℝ := M+price H q+q

theorem power (hh : 0 ≤ H) (ht : t ≤ q) (j : ℕ) :
    exp (H*j)^t ≤ exp (price H q*j) := by
  rw [← exp_natCast_mul,exp_le_exp,price,mul_comm H (q:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr ht) (by positivity)

theorem residual (hh : 0 ≤ H) (ht : t ≤ q) (hj : 1 ≤ j) (M : ℝ) :
    exp (-ask H q M*j)*t*exp (H*j)^t ≤ exp (-M*j) := by
  have h : (t:ℝ) ≤ exp (q*(j:ℝ)) :=
    (Nat.cast_le.mpr ht).trans ((le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Nat.one_le_cast.mpr hj)).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h (exp_pos _).le) (power hh ht j)
    (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  unfold ask
  congr 1
  ring

theorem package (hh : 0 ≤ H) (he : 0 < ε) (hj : 1 ≤ j) (ht : t ≤ q)
    (h : Packed K Q n N k (Arm.test ε k j) D F (exp (H*j)^t)
      (exp (-ask H q M*j)*t*exp (H*j)^t) (exp (3*ε*j)^t)) :
    Packed K Q n N k (Arm.test ε k j) D F (exp (price H q*j)) (exp (-M*j))
      (exp (price (3*ε) q*j)) :=
  h.mono (power hh ht j) (residual hh ht hj M) (power (by positivity) ht j)

theorem original (he : 0 < ε) (hu : ε ≤ 1)
    (h : Packed K Q n N k (Arm.test ε k j) D F (exp (B*j)) E W) (z : ↥S → A) :
    testNorm k 1 (F z) ≤ exp ((B+1)*j) := by
  refine (Expense.restore he k j _).trans ((mul_le_mul_of_nonneg_left (h.bound z)
    (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
