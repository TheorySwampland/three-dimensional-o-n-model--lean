module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Innovation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a bounded test between nearby laws. A large mass ratio
is charged to the log likelihood under the receiving law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect values attained)
open scoped Classical

variable {X I J : Type} [Fintype X] {p q : Law X} {u : X → I} {v : X → J}
    {f g : X → ℝ} {k : ℕ} {M : ℝ}


open Meet.Taylor (logChange)

variable {B d : ℝ}

private theorem heavy (p q : Law X) (x : X) (h : 2*p.mass x < q.mass x) :
    1 ≤ 2*|logChange p q x| := by
  have hl := log_mass q p x
  rw [log_swap p q] at hl
  have hs := mul_le_mul_of_nonneg_left (neg_le_abs (logChange p q x)) (q.positive x).le
  apply le_of_mul_le_mul_left _ (q.positive x)
  linarith only [hl,h,hs]

private theorem split (p q : Law X) (k t : ℕ) (hf : ∀ x, |f x| ≤ B) :
    q.mean (fun x => |f x|^k) ≤ 2*p.mean (fun x => |f x|^k) +
      B^k * 2^(t*k) * q.mean (fun x => |logChange p q x|^(t*k)) := by
  simp only [Law.mean,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hp := p.positive x
  have hq := q.positive x
  have hB := (abs_nonneg _).trans (hf x)
  rcases le_or_gt (q.mass x) (2*p.mass x) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  have hbig := one_le_pow₀ (heavy p q x h) (n := t*k)
  calc
    _ ≤ q.mass x * B^k * (2*|logChange p q x|)^(t*k) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hf x) k) hq.le).trans
        (le_mul_of_one_le_right (by positivity) hbig)
    _ = _ := by rw [mul_pow]; ring

theorem Moment.cross {t : ℕ} (h : Moment p k M f) (hf : ∀ x, |f x| ≤ B)
    (hB : 0 ≤ B) (hd : Moment q (t*k) d (logChange p q)) (hk : 0 < k) :
    Moment q k (3*(M + B*(2*d)^t)) f := by
  let C := M + B*(2*d)^t
  have hm := h.nonneg
  have hd₀ := hd.nonneg
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨by positivity,(split p q k t hf).trans ?_⟩
  calc
    _ ≤ 2*M^k + B^k * 2^(t*k) * d^(t*k) :=
      add_le_add (mul_le_mul_of_nonneg_left h.bound (by positivity))
        (mul_le_mul_of_nonneg_left hd.bound (by positivity))
    _ = 2*M^k + (B*(2*d)^t)^k := by rw [mul_pow,← pow_mul,mul_pow,mul_assoc]
    _ ≤ 2*C^k + C^k := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm
        (le_add_of_nonneg_right (by positivity)) k) (by positivity))
          (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hm) k)
    _ = 3*C^k := by ring
    _ ≤ (3*C)^k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk.ne') (pow_nonneg hC k)

theorem Moment.flip {r : Law X} (h : Moment r k M (logChange p q)) :
    Moment r k M (logChange q p) :=
  h.dom fun x => by rw [log_swap p q,abs_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
