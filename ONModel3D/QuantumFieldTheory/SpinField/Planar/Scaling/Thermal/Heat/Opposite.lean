module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

/-! The opposite-orientation inequality in `heated/budget.md` (3).
The doubled-angle Gram estimate is used first at finite volume and
then in the heated row with arbitrary unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open scoped Topology

theorem pair_free {b : ℝ} (hb : 0 ≤ b) (p q : Charge Site) :
    readCharge (freeState b) p ^ 2 * readCharge (freeState b) q ^ 2 ≤
      readCharge (freeState b) (p*q) * readCharge (freeState b) (q/p) := by
  have ht := Bridge.Separation.tendsto_full (β := betaChi) ∅ hb
  refine le_of_tendsto_of_tendsto (((ht p).pow 2).mul ((ht q).pow 2))
    ((ht _).mul (ht _)) (Eventually.of_forall fun n => ?_)
  simp only [map_mul, map_div]
  exact XY.fourier_pair_le _ (fun _ => hb) _ _

variable {n : ℕ}

def append (b : Bool) (s : Fin n → Bool) : Fin (n+2) → Bool :=
  Fin.cons b (Fin.cons (!b) s)

def tail {α : Type} (y : Fin (n+2) → α) : Fin n → α := fun i => y i.succ.succ

theorem charge_append (b : Bool) (s : Fin n → Bool) (x : Fin (n+2) → Site) :
    charge (append b s) x = single b (x 0) * (single (!b) (x 1) * charge s (tail x)) := by
  rw [charge, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [append, Fin.cons_zero, Fin.cons_succ]
  rfl

theorem charge_positive (s : Fin n → Bool) (x : Fin (n+2) → Site) :
    charge (append true s) x =
      Kernel.word (x 0, x 1) * charge s (tail x) := by
  rw [charge_append, Kernel.word, div_eq_mul_inv, mul_assoc]
  rfl

theorem charge_negative (s : Fin n → Bool) (x : Fin (n+2) → Site) :
    charge (append false s) x =
      charge s (tail x) / Kernel.word (x 0, x 1) := by
  rw [charge_append, Kernel.word, div_eq_mul_inv _ (evaluation _ / evaluation _), inv_div,
    div_eq_mul_inv]
  change (evaluation (x 0))⁻¹ * (evaluation (x 1) * charge s (tail x)) =
    charge s (tail x) * (evaluation (x 1) * (evaluation (x 0))⁻¹)
  ac_rfl

theorem pair_scaled {b : ℝ} (hb : 0 ≤ b) (z : ℝ) (s : Fin n → Bool)
    (x : Fin (n+2) → Site) :
    (z^2 * readCharge (freeState b) (Kernel.word (x 0, x 1)))^2 *
      (z^n * readCharge (freeState b) (charge s (tail x)))^2 ≤
    (z^(n+2) * readCharge (freeState b) (charge (append true s) x)) *
      (z^(n+2) * readCharge (freeState b) (charge (append false s) x)) := by
  rw [charge_positive, charge_negative, mul_pow, mul_pow,
    mul_mul_mul_comm, mul_mul_mul_comm (z ^ (n+2)) _ (z ^ (n+2)), ← mul_pow, mul_comm (z^2),
    ← pow_add, ← sq]
  exact mul_le_mul_of_nonneg_left (pair_free hb _ _) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
