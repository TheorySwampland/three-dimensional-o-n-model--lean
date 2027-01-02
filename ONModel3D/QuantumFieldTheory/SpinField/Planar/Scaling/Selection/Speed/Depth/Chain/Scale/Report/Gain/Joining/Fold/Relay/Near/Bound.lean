module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Near.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Give all short-lag coefficients one bound with a growth rate independent of the coefficient-test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near

open Filter Finset PowerSeries WordJet TreeJet Real
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {H K E : ℝ}

variable {B D σ ε τ γ : ℝ} {o : ℕ}

variable (h : Route S d n)
    (ho : Price S d (h.panel n) O (K*exp (-τ*j)) H)

include ho

theorem bound (hn : n ≤ d.m) (hi : i < n) (hB : 1 ≤ B) (hξ : d.ξ ≤ exp (-τ*j))
    (b : κ) :
    testNorm d.k d.r (S.term B O i n b) ≤
      factor κ H K * exp (exponent B d.B * ((n-i:ℕ):ℝ)) * exp (-τ*j) := by
  have hb := zero_le_one.trans hB
  have hx := mul_le_mul_of_nonneg_left hξ ho.guard.nonneg
  have hu := bridge h ho hn hi b
  rw [System.term,test_scale,abs_of_nonneg (pow_nonneg hb _),← scale κ hB d.scale]
  refine mul_le_mul_of_nonneg_left (hu.trans ?_) (pow_nonneg hb _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hx le_rfl)
      (pow_nonneg (zero_le_one.trans d.scale) _)) (by norm_num)) (Nat.cast_nonneg _)

theorem coefficient (hn : n ≤ d.m) (hi : i < n) (hB : 1 ≤ B) (hξ : d.ξ ≤ exp (-τ*j))
    (hσ : 0 < σ) (hd : d.r = Arm.test σ d.k j)
    (hf : exp (σ*j)*factor κ H K ≤ exp (ε*j)) (b : κ) (hl : o ≤ d.k) :
    |coeff o (S.term B O i n b)| ≤
      exp (ε*j)*exp (exponent B d.B * ((n-i:ℕ):ℝ) - τ*j) := by
  have hu := bound h ho hn hi hB hξ b
  rw [hd] at hu
  refine (Relay.extract hσ d.k j hl _).trans ((mul_le_mul_of_nonneg_left hu
    (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← mul_assoc, mul_assoc (exp (σ*j)*factor κ H K),← Real.exp_add,
    neg_mul,← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Near
end
