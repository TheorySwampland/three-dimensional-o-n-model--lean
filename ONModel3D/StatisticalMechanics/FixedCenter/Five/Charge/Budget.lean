module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Payment
import Mathlib.Tactic.Positivity

/-! Only the ordinary displacement is discounted in the weighted budget.
Thus the same bound pays for the fully discounted unweighted budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Real
open Split (Box)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {d : V → ℝ} {ℓ D r k : ℝ} {K : ℕ}

theorem Frame.payment_scale (G : Frame V E) (hk : 1 ≤ k) (i : V) :
    k ^ (1-G.ℓ) * G.payment 1 i ≤ G.payment k i := by
  have ht := G.tail_nonneg i
  have hr := G.hr
  have hh := power_weight G.hl hk
  rw [Frame.payment, Frame.payment, one_rpow, one_mul, mul_add]
  refine add_le_add ?_ (mul_le_of_le_one_left (by positivity) hh)
  split
  · exact le_rfl
  · exact mul_le_of_le_one_left
      (add_nonneg zero_le_one (div_nonneg (G.visits_nonneg i) (G.box.pos i).le)) hh

theorem budget_nonneg (h : Network u v J D) (t : E → ℝ) (hd : Box d)
    (hl : 1 < ℓ) (hu : ℓ < 2) (hr : 0 < r) (hr' : r ≤ 1) (hk : 1 ≤ k) (hK : D^2 / 2 ≤ K) :
    0 ≤ budget u v J t d ℓ r k K := by
  obtain ⟨C,hC⟩ := exists_bound D ℓ
  let G : Frame V E := ⟨u,v,J,t,d,D,C,ℓ,r,K,h,hd,hC,hl,hu,hr,hr',hK⟩
  exact G.budget_nonneg hk

theorem budget_scale (h : Network u v J D) (t : E → ℝ) (hd : Box d)
    (hl : 1 < ℓ) (hu : ℓ < 2) (hr : 0 < r) (hr' : r ≤ 1) (hk : 1 ≤ k) (hK : D^2 / 2 ≤ K) :
    k ^ (1-ℓ) * budget u v J t d ℓ r 1 K ≤ budget u v J t d ℓ r k K := by
  obtain ⟨C,hC⟩ := exists_bound D ℓ
  let G : Frame V E := ⟨u,v,J,t,d,D,C,ℓ,r,K,h,hd,hC,hl,hu,hr,hr',hK⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => G.payment_scale hk i
  rw [← Finset.mul_sum, G.payment_sum, G.payment_sum] at hh
  exact hh

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
