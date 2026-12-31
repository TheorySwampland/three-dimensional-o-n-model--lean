module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Scale

/-! Iteration with all constants chosen before passing to large widths.
The posterior input at one sufficiently large order is enough for the
whole induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)
variable {δ x l a ε ε' : ℝ}

theorem Damped.weaken (w : Damped N L b d β h r ε) (he : ε ≤ ε') :
    Damped N L b d β h r ε' :=
  fun v hv ht i j hij => (w v hv ht i j hij).trans he

theorem iterate (e : Rotated E k) (hN : 2 ≤ N.val) (hβ : 0 ≤ β)
    (hδ : 0 < δ) (hd : δ < 1) (m : ℕ) (ha : 0 < a) (ha' : a ≤ 1/8) :
    ∀ᶠ x : ℝ in atTop, ∀ L b d : ℕ+, Room L b d x (lengthScale δ x) →
      ∀ h : ℝ, x^(-2+δ) ≤ h → h ≤ 1 →
      Damped N L b d β h (deletion δ x) (1/x^(m+20)) →
      At L b d E β h (lengthScale δ x) (a * lengthScale δ x) (price x (deletion δ x) m) := by
  induction m generalizing a with
  | zero =>
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx L b d w h hh hh' _
    exact start w e (le_trans (by positivity) hh) hh' _ _ _
  | succ m ih =>
    filter_upwards [eventually_ge_atTop (1:ℝ),scale_at hδ hd ha (6*β+1),
      ih (show 0 < a/64 by positivity) (by linarith only [ha'])]
      with x hx s hprev L b d w h hh hh' hw
    have hx' := zero_lt_one.trans_le hx
    have hw' := hw.weaken (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hx (show m+20 ≤ m.succ+20 by omega)))
    exact pass w e hN hβ (lt_of_lt_of_le (by positivity) hh) hh' (available hx' hh)
      ha ha' s hw' (hprev _ _ _ w h hh hh' hw')

theorem field_lower (hx : 1 ≤ x) (hδ : 0 < δ) (hh : x^(-2+δ) ≤ h) : 1/x^2 ≤ h := by
  have hx' := zero_lt_one.trans_le hx
  have he := Real.rpow_le_rpow_of_exponent_le hx
    (show -(2:ℝ) ≤ -2+δ by linarith only [hδ])
  rw [Real.rpow_neg hx'.le,Real.rpow_two,← one_div] at he
  exact he.trans hh

theorem recover (hx : 1 ≤ x) (hδ : 0 < δ) (hh : x^(-2+δ) ≤ h)
    {m P : ℕ} (hm : (P:ℝ)+12 ≤ δ/300*m) {K : ℝ}
    (he : h^2*K ≤ price x (deletion δ x) m) : x^P * K ≤ 1 := by
  have hx' := zero_lt_one.trans_le hx
  have hh' : 0 < h := lt_of_lt_of_le (by positivity) hh
  have hr : x^(P+12) ≤ (deletion δ x)^m := by
    rw [deletion,← Real.rpow_mul_natCast hx'.le,← Real.rpow_natCast,Nat.cast_add]
    exact Real.rpow_le_rpow_of_exponent_le hx (by simpa using hm)
  refine le_of_mul_le_mul_left ?_ (show 0 < h^2 by positivity)
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^P)).trans (le_trans ?_
    (pow_le_pow_left₀ (by positivity) (field_lower hx hδ hh) 2))
  rw [price,size]
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hr) (by positivity)) (le_of_eq ?_)
  rw [pow_add]
  field_simp

theorem long_range (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hk : k ≠ 0)
    (hδ : 0 < δ) (hd : δ < 1) (ht : 0 < t) (P : ℕ) :
    ∃ Q : ℕ, ∀ᶠ x : ℝ in atTop, ∀ L b d : ℕ+, Room L b d x (lengthScale δ x) →
      ∀ h : ℝ, x^(-2+δ) ≤ h → h ≤ 1 →
      Damped N L b d β h (deletion δ x) (1/x^Q) →
      ∀ z : Torus L b d, t * lengthScale δ x ≤ (separation z : ℝ) →
        x^P * torusKernel 0 k β h (High.box L b d) z ≤ 1 := by
  obtain ⟨E,e⟩ := rotated hk
  obtain ⟨m,hm⟩ := exists_nat_ge (((P:ℝ)+12)/(δ/300))
  rw [div_le_iff₀ (by positivity),mul_comm (m:ℝ)] at hm
  have hu : 0 < min t (1/8) := lt_min ht (by norm_num)
  refine ⟨m+20,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),iterate e hN hβ hδ hd m hu (min_le_right _ _)]
    with x hx hw L b d w h hh hh' hq z hz
  have hl : 0 ≤ lengthScale δ x := by unfold lengthScale; positivity
  apply recover hx hδ hh hm
  exact e.singleton hl (hw _ _ _ w h hh hh' hq) z
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) hl).trans hz)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
