module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Replacement

/-! Two groups of measured legs need one moment each. A fixed number of direct factors is paid for by a uniform bound before multiplying the groups. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Filter Finset Real TreeJet WordJet PowerSeries Reference
open Lag.Puncture
open Lag.Puncture.Condition (Strong Moderate)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open UniqueCFT.Report (Law)
open scoped Classical

variable {I J Ω : Type} [Fintype Ω] {Q : Model Ω} {k : ℕ} {L B Z : ℝ}
    {X Y O : Ω → Direction} {p : I → Ω → Direction} {f g : J → Ω → Direction}

def Subproduct (Q : Model Ω) (k : ℕ) (L : ℝ) (p : I → Ω → Direction) : Prop :=
  ∀ E : Finset I, Strong Q k L (∏ i ∈ E, p i)

theorem strong_mul (h : Strong Q k L X)
    (hB : 0 ≤ B) (ho : ∀ i, testNorm k 1 (O i) ≤ B) :
    Strong Q k (L*B) (X*O) := by
  refine ⟨mul_nonneg h.nonneg hB,?_⟩
  have hb := h.bound
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (pow_nonneg hB _))
  rw [Law.mean,Law.mean,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_assoc,← mul_pow,Pi.mul_apply,abs_of_nonneg (apply_nonneg ..),
    abs_of_nonneg (apply_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg ..)
    ((map_mul_le_mul ..).trans (mul_le_mul_of_nonneg_left (ho i) (apply_nonneg ..))) _)
    (Q.positive i).le

theorem moderate (hx : Strong Q k L X) (hy : Strong Q k L Y)
    (hB : 1 ≤ B) (hZ : L*B ≤ Z) (ho : ∀ i, testNorm k 1 (O i) ≤ B) :
    Moderate Q k Z ((X*Y)*O) := by
  have hx' : Strong Q k Z X := BoundedJet.mono hx ((le_mul_of_one_le_right hx.nonneg hB).trans hZ)
  have hy' : Strong Q k Z (Y*O) := BoundedJet.mono (strong_mul hy (zero_le_one.trans hB) ho) hZ
  rw [mul_assoc]
  exact hx'.mul hy'

theorem moderate_pair (hx : Strong Q k L X) (hy : Strong Q k L Y)
    (hB : 1 ≤ B) (hZ : L*B ≤ Z) : Moderate Q k Z (X*Y) := by
  simpa only [mul_one] using moderate (O := 1) hx hy hB hZ (fun _ => (test_one ..).trans_le hB)

omit [Fintype Ω] in
theorem bounded (hB : 1 ≤ B) (hg : ∀ j x, testNorm k 1 (g j x) ≤ B)
    (E : Finset J) {P : ℕ} (hE : E.card ≤ P) (x : Ω) :
    testNorm k 1 ((∏ j ∈ E, g j) x) ≤ B^P := by
  rw [Finset.prod_apply]
  refine le_trans ?_ (pow_le_pow_right₀ hB hE)
  simpa only [prod_const] using WordJet.prod_le (test_one k 1).le E
    (fun j => g j x) (B := fun _ => B) fun j _ => hg j x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
