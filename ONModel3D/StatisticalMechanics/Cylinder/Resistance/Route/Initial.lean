module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route.Strong
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Path
import Mathlib.Tactic

/-! A lower bound on the diagonal average supplies a good endpoint.
Transport both its legs back to the origin along the same short route. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route

open Sign
open Filter Typical

variable {β C a : ℝ} {n : ℕ}

private theorem endpoint (hn : 0 < n) (f : Site → ℝ)
    (h : a * (n:ℝ)^3 ≤ ∑ v ∈ cube n, f v) : ∃ v ∈ cube n, a ≤ f v := by
  by_contra! h₀
  have h₁ := Finset.sum_lt_sum_of_nonempty (cube_nonempty hn) h₀
  rw [Finset.sum_const, nsmul_eq_mul, cube_card, Nat.cast_pow, mul_comm] at h₁
  exact h₁.not_ge h

private theorem transfer {r : ℝ} (hβ : 0 < β) (hn : 0 < n)
    (hr : Real.exp (-(C*n)) * Real.exp (-(C*n)) ≤
      cost β (3*n) * Real.exp (2*|Real.log a|) * r) :
    Real.exp (-(2*C + 4*toll β (budget β) 1 + 2*|Real.log a|)*n) ≤ r := by
  rw [cost, ← Real.exp_add, ← Real.exp_add, ← inv_mul_le_iff₀ (Real.exp_pos _),
    ← Real.exp_neg, ← Real.exp_add] at hr
  refine le_trans (Real.exp_le_exp.mpr ?_) hr
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := toll_pos hβ (budget_pos hβ) (by decide : 0 < 1)
  push_cast
  linarith only [mul_nonneg ht.le (sub_nonneg.mpr h),
    mul_nonneg (abs_nonneg (Real.log a)) (sub_nonneg.mpr h)]

theorem initial (hβ : 0 < β) (hC : 0 < C) (ha : 0 < a) :
    ∃ W > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] (p : Site →+ T)
        (h : ℝ), 0 < h → h ≤ 1 → ∀ (i : T) {x : T → ℝ}, 0 ≤ x → x ≤ 1 →
        a * (n:ℝ)^3 ≤ ∑ u ∈ cube n, M (interaction β p) (fun _ => h) x (i+p u) (i+p u) →
        (∀ v ∈ cube n, Real.exp (-(C*n)) ≤
          Sign.weight x ((Spread.path 0 0 v).image (fun u => i+p u))) →
        Real.exp (-W*n) ≤ m (interaction β p) (fun _ => h) x i := by
  have ht := toll_pos hβ (budget_pos hβ) (by decide : 0 < 1)
  refine ⟨2*C + 4*toll β (budget β) 1 + 2*|Real.log a|, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn T _ _ _ p h hh hu i x hx hx' hd hw
  let f (u : Site) := i + p u
  let K := M (interaction β p) (fun _ => h) x
  obtain ⟨v,hv,h₁⟩ := endpoint hn (fun u => K (f u) (f u)) hd
  have hy : Real.exp (-|Real.log a|) ≤ K (f v) (f v) :=
    (Real.exp_le_exp.mpr (neg_abs_le (Real.log a))).trans ((Real.exp_log ha).le.trans h₁)
  obtain ⟨U,hU,q⟩ := Spread.route 0 0 hv
  obtain ⟨V,hV,r⟩ := q.map (E' := fun a b => 0 < interaction β p a b) f
    (fun _ _ e => hβ.trans_le (e.map hβ p i))
  rw [show f 0 = i by simp [f], zero_add] at r
  let S := (Spread.path 0 0 v).image f
  have hVS : V ⊆ S := hV.trans (Finset.image_subset_image hU)
  have hJ : S.card ≤ 3*n := Finset.card_image_le.trans (Spread.path_card 0 0 hv)
  have hv' := (hw v hv).trans (weight_anti hx hx' hVS)
  have hm := field_le hβ p hh (fun k => by rw [abs_of_nonneg (hx k)]; exact hx' k) i
  refine le_trans (transfer (a := a) hβ hn ?_) hm
  exact (mul_self_le_mul_self (Real.exp_pos _).le hv').trans
    (drag_weight hβ p hh hu hx hx' hJ hy r r hVS hVS)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Route
end
