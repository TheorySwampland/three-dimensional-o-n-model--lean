module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the accuracy before the box. The bound for the uniform norm does not depend on that accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Filter Real
open MeasureTheory Network
open Network.Flow.Mark (Book)
open TreeJet (Setting)
open Clock (Budget)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {σ ε M B R : ℝ} {i j k l N : ℕ}

def growth (u : Setting ν b D A₀ C₀ q a) := 4 + 2*Clock.base u 2

structure Allowance (d : Fee κ) (j i : ℕ) (R σ ε M H : ℝ) : Prop where
  cap : exp (σ*j)*(count κ i ((d.k+1:ℝ)*exp (ε*j))*d.B^(j+i)) ≤ exp (H*j)
  error : exp (σ*j)*(count κ i ((d.k+1:ℝ)*exp (ε*j))*d.ξ) ≤ exp (-M*j)
  mass : exp (σ*j)*cost d R (6*exp (σ*j)) 1 i ((d.k+1:ℝ)*exp (ε*j)) ≤ exp (4*ε*j)

theorem uniform (t : Budget u k 2 2 σ) (hσ : 0 < σ) (hε : σ ≤ ε) (hu : ε ≤ 1)
    (hM : M+4 ≤ t.M) (L : ℝ) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ hj : 1 ≤ j, ∀ i ≤ j, ∀ R : ℝ, 1 ≤ R → R ≤ L*(j:ℝ)^N →
      Allowance (t.fee (Arm.test σ k j) j hj) j i R σ ε M (growth u) := by
  let d := t.fee 1 1 le_rfl
  filter_upwards [count_bound κ (hσ.trans_le hε) k,cost_bound d hσ hε L k N]
    with j hc hm hj i hi R hr hR
  have h := hc i hi
  have hh : exp (σ*j)*exp (3*ε*j) ≤ exp (4*ε*j) := by
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) j)]
  have hz := (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans hh
  have hb := Clock.base_one u 2
  have hp : (Clock.base u 2)^(j+i) ≤ exp ((2*Clock.base u 2)*j) := by
    have he : Clock.base u 2 ≤ exp (Clock.base u 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    refine (pow_le_pow_right₀ hb (show j+i ≤ 2*j by omega)).trans ?_
    refine (pow_le_pow_left₀ (zero_le_one.trans hb) he (2*j)).trans_eq ?_
    rw [← exp_natCast_mul,Nat.cast_mul,Nat.cast_ofNat]
    congr 1
    ring
  have hw := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) j)
  constructor
  · rw [← mul_assoc]
    refine (mul_le_mul hz hp (pow_nonneg (zero_le_one.trans hb) _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,growth]
    linarith only [hw]
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hz (exp_pos (-t.M*j)).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [hw,mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg (α := ℝ) j)]
  exact (mul_le_mul_of_nonneg_left (hm i hi R hr hR) (exp_pos _).le).trans hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
