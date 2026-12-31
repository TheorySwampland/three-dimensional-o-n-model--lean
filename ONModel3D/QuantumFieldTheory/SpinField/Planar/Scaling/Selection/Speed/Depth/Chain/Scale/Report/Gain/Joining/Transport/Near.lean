module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Image
import Mathlib.Tactic.Positivity

/-! Transfer a bounded moment between finite laws using only the total variation of their tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Finset Carrier.Balance
open UniqueCFT.Report (Law)

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : Law X} {r s : Law Y}
    {u : X → Y} {δ ε B M : ℝ} {k : ℕ} {f : X → ℝ}

/-- Total variation with the convention that the test takes values in [-1,1]. -/
def Near (p q : Law X) (δ : ℝ) : Prop :=
  ∀ {B : ℝ} {f : X → ℝ}, 0 ≤ B → (∀ x, |f x| ≤ B) → |p.mean f - q.mean f| ≤ B*δ

theorem Near.of_sum (h : ∑ x, |p.mass x - q.mass x| ≤ δ) : Near p q δ := by
  intro B f hB hf
  rw [Law.mean,Law.mean,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h hB))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

theorem Near.symm (h : Near p q δ) : Near q p δ := by
  intro B f hB hf
  rw [abs_sub_comm]
  exact h hB hf

theorem Near.mono (h : Near p q δ) (he : δ ≤ ε) : Near p q ε := by
  intro B f hB hf
  exact (h hB hf).trans (mul_le_mul_of_nonneg_left he hB)

theorem Near.image (h : Near p q δ) (hp : Image p r u) (hq : Image q s u) :
    Near r s δ := by
  intro B f hB hf
  rw [← hp.mean,← hq.mean]
  exact h hB (fun x => hf (u x))

theorem Near.moment (h : Near p q (ε^k)) (hk : 0 < k) (he : 0 ≤ ε) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (hm : Moment p k M f) : Moment q k (M+B*ε) f := by
  have hb := mul_nonneg hB he
  refine ⟨add_nonneg hm.nonneg hb,le_trans ?_ (pow_add_pow_le hm.nonneg hb hk.ne')⟩
  have hu := h.symm (f := fun x => |f x|^k) (pow_nonneg hB k)
    (fun x => by
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf x) k)
  rw [mul_pow]
  exact (sub_le_iff_le_add'.mp (abs_le.mp hu).2).trans (add_le_add hm.bound le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
