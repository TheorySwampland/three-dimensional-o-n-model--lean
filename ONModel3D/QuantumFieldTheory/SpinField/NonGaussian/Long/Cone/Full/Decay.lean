module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Damp
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Price

/-! Rooted loops commute with every path. A loop at x first and the path afterwards read the radius left at x, so one averaging step takes away the weighted absolute time of the path. Its iterates give the powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r : I → ℝ} {v : I → ℝ} {a b x : I} {f h : Reading I} {n : ℕ} {k : Kernel I}

theorem self_act (hq : 0 ≤ q) (x : I) :
    act (bare g x x) (Z g) q = ENNReal.ofReal (q x) * Z g q := by
  have h := bare_act g (measurable_const (a := (1:ℝ≥0∞))) q x x
  rw [show Z g * (fun _ : I → ℝ => (1:ℝ≥0∞)) = Z g from mul_one (Z g)] at h
  rw [h,show (fun _ : I → ℝ => (1:ℝ≥0∞)) = 1 from rfl,Marked.total_one g hq,response_self g hq,mul_comm]

omit [DecidableEq I] in
theorem lag_one (hv : 0 ≤ v) (h : r ≤ q) :
    lag (fun x => ENNReal.ofReal (v x)) q r = ENNReal.ofReal (∑ x, v x * (q x-r x)) := by
  rw [lag,ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hv x) (sub_nonneg.mpr (h x))]
  exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (hv x)).symm

/-- One step of the average spends the weighted time of the path once. -/
theorem loop_path (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (k : Kernel I) :
    loop g v (path g k 1) q + path g (attach (fun x => ENNReal.ofReal (v x)) k) 1 q =
      path g k 1 q := by
  have hz (r : I → ℝ) : Z g r * path g k 1 r = act k (Z g) r := by
    simp only [path,Pi.one_apply,mul_one]
    exact ENNReal.mul_div_cancel (Z_pos g r).ne' (Z_top g r)
  have hm (x : I) : Measurable fun r : I → ℝ => ENNReal.ofReal (r x) * Z g r :=
    (measurable_pi_apply x).ennreal_ofReal.mul (measurable_Z g)
  have hl (x : I) : act (bare g x x) (fun r => Z g r * path g k 1 r) q =
      act k (fun r => ENNReal.ofReal (r x) * Z g r) q := by
    rw [show (fun r => Z g r * path g k 1 r) = act k (Z g) from funext hz,
      act_comm _ _ (measurable_Z g)]
    exact congr _ hq fun r hr _ => self_act g hr x
  have hd (x : I) : Measurable fun r : I → ℝ => ENNReal.ofReal (q x-r x) * Z g r :=
    (measurable_const.sub (measurable_pi_apply x)).ennreal_ofReal.mul (measurable_Z g)
  have ha : act (attach (fun x => ENNReal.ofReal (v x)) k) (fun r => Z g r * (1:Reading I) r) q =
      ∑ x, ENNReal.ofReal (v x) * act k (fun r => ENNReal.ofReal (q x-r x) * Z g r) q := by
    simp only [Pi.one_apply,mul_one]
    rw [attach_eq _ _ (measurable_Z g)]
    simp only [lag,Finset.sum_mul,mul_assoc]
    rw [act_sum k Finset.univ (f := fun x r => ENNReal.ofReal (v x) *
      (ENNReal.ofReal (q x-r x) * Z g r)) (fun x _ => (hd x).const_mul _)]
    exact Finset.sum_congr rfl fun x _ => act_scale _ (hd x) _ _
  have hw : (∑ x, ENNReal.ofReal (v x)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hv x,hs,ENNReal.ofReal_one]
  have hp : path g k 1 q = act k (Z g) q / Z g q := by simp only [path,Pi.one_apply,mul_one]
  rw [loop,show path g (attach (fun x => ENNReal.ofReal (v x)) k) 1 q = _ from congrArg (· / Z g q) ha,
    div_eq_mul_inv,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    (show ∑ x, ENNReal.ofReal (v x) * path g k 1 q = _ by rw [← Finset.sum_mul,hw,one_mul])
  rw [hl,mul_assoc,← mul_add,hp]
  refine congrArg (ENNReal.ofReal (v x) * ·) ?_
  have hj : act k (fun r => ENNReal.ofReal (r x) * Z g r) q +
      act k (fun r => ENNReal.ofReal (q x-r x) * Z g r) q = ENNReal.ofReal (q x) * act k (Z g) q := by
    rw [← act_add _ (hm x),← act_scale _ (measurable_Z g)]
    refine congr _ hq fun r hr hr' => ?_
    rw [← add_mul,← ENNReal.ofReal_add (hr x) (sub_nonneg.mpr (hr' x)),add_sub_cancel]
  have ho : ENNReal.ofReal (q x) + ENNReal.ofReal (1-q x) = 1 := by
    rw [← ENNReal.ofReal_add (hq x) (sub_nonneg.mpr (show q x ≤ 1 from hu x)),add_sub_cancel,ENNReal.ofReal_one]
  calc
    _ = (act k (fun r => ENNReal.ofReal (r x) * Z g r) q +
        act k (fun r => ENNReal.ofReal (q x-r x) * Z g r) q) / Z g q +
          ENNReal.ofReal (1-q x) * (act k (Z g) q / Z g q) := by
            simp only [div_eq_mul_inv]
            ring
    _ = (ENNReal.ofReal (q x) + ENNReal.ofReal (1-q x)) * (act k (Z g) q / Z g q) := by
      rw [hj,add_mul,mul_div_assoc]
    _ = _ := by rw [ho,one_mul]

/-- The weight left on a path after n rounds of rooted loops. -/
def fade (v : I → ℝ) (n : ℕ) (q : I → ℝ) : Reading I := fun r =>
  ENNReal.ofReal ((1 - ∑ x, v x * (q x-r x))^n)

omit [DecidableEq I] in
theorem measurable_fade (v : I → ℝ) (n : ℕ) (q : I → ℝ) : Measurable (fade v n q) := by
  unfold fade
  fun_prop

omit [DecidableEq I] in
theorem spent_mem (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hr : 0 ≤ r) (h : r ≤ q) (hu : q ≤ 1) :
    0 ≤ ∑ x, v x * (q x-r x) ∧ ∑ x, v x * (q x-r x) ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (sub_nonneg.mpr (h x)),?_⟩
  refine (Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (hv x) ?_).trans_eq hs
  exact (sub_le_self _ (hr x)).trans (hu x)

theorem damp_path (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ)
    (k : Kernel I) (hk : ∀ r, 0 ≤ r → r ≤ 1 → act k (Z g) r ≠ ∞) :
    damp g v n (path g k 1) q = path g k (fade v n q) q := by
  induction n generalizing k with
  | zero =>
    simp only [damp,Function.iterate_zero,id_eq,path,fade,pow_zero,ENNReal.ofReal_one,Pi.one_apply]
  | succ n ih =>
    let k' := attach (fun x => ENNReal.ofReal (v x)) k
    have hl (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) {F : Reading I} (hF : Measurable F) :
        act k' F r = act k (fun u => ENNReal.ofReal (∑ x, v x * (r x-u x)) * F u) r := by
      rw [attach_eq _ _ hF]
      exact congr _ h₀ fun u hu hu' => by rw [lag_one hv hu']
    have hk' (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : act k' (Z g) r ≠ ∞ := by
      rw [hl r h₀ h₁ (measurable_Z g)]
      refine ne_top_of_le_ne_top (hk r h₀ h₁) (below _ h₀ fun u hu hu' => ?_)
      exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (spent_mem hv hs hu hu' h₁).2)
    have hp (j : Kernel I) : Measurable (path g j 1) := measurable_path g j measurable_one
    have he := damp_congr g v n hq (f := fun r => loop g v (path g k 1) r + path g k' 1 r)
      (h := path g k 1) fun r h₀ h₁ => loop_path g hv hs h₀ (h₁.trans hu) k
    rw [damp_add g v n (measurable_loop g v (hp k)) (hp k'),ih k hk,ih k' hk'] at he
    have hf : path g k' (fade v n q) q ≠ ∞ := by
      refine ENNReal.div_ne_top (ne_top_of_le_ne_top (hk' q hq hu)
        (below _ hq fun u h₀ h₁ => ?_)) (Z_pos g q).ne'
      have hm := spent_mem hv hs h₀ h₁ hu
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr
        (pow_le_one₀ (sub_nonneg.mpr hm.2) (sub_le_self _ hm.1)))
    rw [damp_succ]
    refine (ENNReal.add_left_inj hf).mp (he.trans ?_)
    have hg : Measurable fun u => Z g u * fade v n q u := (measurable_Z g).mul (measurable_fade v n q)
    simp only [path]
    rw [hl q hq hu hg,← ENNReal.add_div,← act_add _ (measurable_weighted g (measurable_fade v (n+1) q))]
    refine congrArg (· / Z g q) (congr _ hq fun u h₀ h₁ => ?_)
    have hm := spent_mem hv hs h₀ h₁ hu
    have h1 := sub_nonneg.mpr hm.2
    simp only [fade]
    rw [mul_left_comm,← mul_add,← ENNReal.ofReal_mul hm.1,← ENNReal.ofReal_add (pow_nonneg h1 _)
      (mul_nonneg hm.1 (pow_nonneg h1 _))]
    refine congrArg (fun t => Z g u * ENNReal.ofReal t) ?_
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
