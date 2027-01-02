module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Scale

/-! Propagate a change in the exterior through the unmodified inner Gram inverse and terminal volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite


open Real (exp log)
open Actual.Ancestor (BoundedJet)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {k : ℕ} {σ H E K : ℝ}



variable {O₀ : (↥V → A) → Direction} {B : ℝ}

theorem bridge (h : Route S d n) (hσ : 0 < σ)
    (hr : d.r = Arm.test σ d.k j) (hi : i < n)
    (hE : 0 ≤ E) (he : ∀ a, testNorm d.k 1 (S.arm O i n a - S.arm O₀ i n a) ≤ E)
    (b : κ) :
    testNorm d.k 1 (S.bridge O i n b - S.bridge O₀ i n b) ≤
      Fintype.card κ * (E*(exp (σ*j)*5)) := by
  rw [System.bridge,System.bridge,← sum_sub_distrib,← nsmul_eq_mul,← card_univ,← sum_const]
  refine (map_sum_le_sum ..).trans (sum_le_sum fun a _ => ?_)
  have h₁ := (h.stage i hi).inverse a b
  rw [hr] at h₁
  have h₂ := (Expense.restore hσ d.k j _).trans
    (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  rw [← sub_mul]
  exact (map_mul_le_mul ..).trans (mul_le_mul (he a) h₂ (apply_nonneg ..) hE)

theorem term (h : Route S d n) (hσ : 0 < σ) (hr : d.r = Arm.test σ d.k j)
    (hB : 0 ≤ B) (hm : m+1 ≤ n)
    (hE : 0 ≤ E) (he : ∀ a,
      testNorm d.k 1 (S.arm O (n-(m+1)) n a - S.arm O₀ (n-(m+1)) n a) ≤ E)
    (b : κ) {q : ℕ} (hq : q ≤ d.k) :
    |arm S B O n m b q - arm S B O₀ n m b q| ≤
      B^(3*(m+1)) * (Fintype.card κ * (E*(exp (σ*j)*5))) := by
  rw [arm,arm,System.term,System.term,← map_sub,← mul_sub,coeff_C_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hB _),Nat.sub_sub_self hm]
  exact mul_le_mul_of_nonneg_left ((Density.Residue.observe hq).trans
    (bridge h hσ hr (by omega) hE he b)) (pow_nonneg hB _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
