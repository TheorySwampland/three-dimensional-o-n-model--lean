module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result

/-! Weaken the graph by the rooted loops. The average response is the ordinary bridge with its weight for lost time, and the same holds for one mark. In every weakened graph the three positive endpoints satisfy the same triangle inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Bridge.Chain Bridge.Chain.Marks
open scoped ENNReal
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q r v κ : I → ℝ} {a b x : I} {n : ℕ}

theorem loop_const (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (c : ℝ≥0∞) :
    loop g v (fun _ => c) q = c := by
  have hw : (∑ x, ENNReal.ofReal (v x)) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hv x,hs,ENNReal.ofReal_one]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
    (show ∑ x, ENNReal.ofReal (v x) * c = c by rw [← Finset.sum_mul,hw,one_mul])
  refine congrArg (ENNReal.ofReal (v x) * ·) ?_
  rw [show (fun r => Z g r * c) = fun r => c * Z g r from funext fun _ => mul_comm ..,
    act_scale _ (measurable_Z g),self_act g hq,mul_div_assoc,
    ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q),mul_comm c,← add_mul,
    ← ENNReal.ofReal_add (hq x) (sub_nonneg.mpr (show q x ≤ 1 from hu x)),add_sub_cancel,
    ENNReal.ofReal_one,one_mul]

theorem damp_const (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (c : ℝ≥0∞) :
    damp g v n (fun _ => c) q = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [damp_succ]
    exact (damp_congr g v n hq fun r h₀ h₁ => loop_const g hv hs h₀ (h₁.trans hu) c).trans ih

theorem damp_sum {J : Type*} (v : I → ℝ) (n : ℕ) (T : Finset J) (c : J → ℝ≥0∞) {f : J → Reading I}
    (hf : ∀ j, Measurable (f j)) (q : I → ℝ) :
    damp g v n (fun r => ∑ j ∈ T, c j * f j r) q = ∑ j ∈ T, c j * damp g v n (f j) q := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [zero_mul] using damp_scale g v n (measurable_const (a := (0:ℝ≥0∞))) 0 q
  | insert j T hj ih =>
    simp only [Finset.sum_insert hj]
    rw [damp_add g v n ((hf j).const_mul _) (Finset.measurable_fun_sum _ fun i _ => (hf i).const_mul _),
      damp_scale g v n (hf j),ih]

/-- The weight for lost time as a real function of the radii left. -/
def left (v : I → ℝ) (n : ℕ) (q r : I → ℝ) : ℝ := (1 - ∑ x, v x * (q x-r x))^n

omit [DecidableEq I] in
@[fun_prop] theorem continuous_left (v : I → ℝ) (n : ℕ) (q : I → ℝ) : Continuous (left v n q) := by
  unfold left
  fun_prop

omit [DecidableEq I] in
theorem left_mem (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (n : ℕ) (hr : 0 ≤ r) (h : r ≤ q) (hu : q ≤ 1) :
    0 ≤ left v n q r ∧ left v n q r ≤ 1 := by
  have hm := spent_mem hv hs hr h hu
  have h1 := sub_nonneg.mpr hm.2
  exact ⟨pow_nonneg h1 _,pow_le_one₀ h1 (sub_le_self _ hm.1)⟩

theorem damp_response (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (a b : I) :
    damp g v n (fun r => ENNReal.ofReal (response g r a b)) q =
      ENNReal.ofReal (∫ t, left v n q (t 0) ∂Marked.law g q a b) := by
  have hk (r : I → ℝ) (hr : 0 ≤ r) : act (bare g a b) (Z g) r =
      Z g r * ENNReal.ofReal (response g r a b) := read_simple g a b hr
  have he := damp_congr g v n hq (f := fun r => ENNReal.ofReal (response g r a b))
    (h := path g (bare g a b) 1) fun r hr _ => by
      simp only [path,Pi.one_apply,mul_one]
      rw [hk r hr,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g r).ne' (Z_top g r)]
  rw [he,damp_path g hv hs hq hu n _ fun r hr _ => by
    rw [hk r hr]; exact ENNReal.mul_ne_top (Z_top g r) ENNReal.ofReal_ne_top,path,
    read_end g a b hq hu (A := fun r => Z g r * fade v n q r) (continuous_left v n q)
      (fun r h₀ h₁ => (left_mem hv hs n h₀ h₁ hu).1) (fun r _ _ => rfl),mul_comm,
    ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q)]

theorem damp_pair (hv : 0 ≤ v) (hs : ∑ x, v x = 1) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) (a b x : I) :
    damp g v n (fun r => ENNReal.ofReal (pairResponse g r a b x / 2)) q =
      ENNReal.ofReal (∫ t, (q x-t 0 x) * left v n q (t 0) ∂Marked.law g q a b) := by
  have hk (r : I → ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) : act (atSite x (bare g a b)) (Z g) r =
      Z g r * ENNReal.ofReal (pairResponse g r a b x / 2) := by
    rw [atSite_eq _ _ (measurable_Z g)]
    exact time_simple g a b x hr hr'
  have he := damp_congr g v n hq (f := fun r => ENNReal.ofReal (pairResponse g r a b x / 2))
    (h := path g (atSite x (bare g a b)) 1) fun r hr hr' => by
      simp only [path,Pi.one_apply,mul_one]
      rw [hk r hr (hr'.trans hu),mul_comm,ENNReal.mul_div_cancel_right (Z_pos g r).ne' (Z_top g r)]
  have hm : Measurable fun r => Z g r * fade v n q r := measurable_weighted g (measurable_fade v n q)
  rw [he,damp_path g hv hs hq hu n _ fun r hr hr' => by
    rw [hk r hr hr']; exact ENNReal.mul_ne_top (Z_top g r) ENNReal.ofReal_ne_top,path,
    atSite_eq _ _ hm]
  have hf : Continuous fun r : I → ℝ => (q x-r x) * left v n q r := by fun_prop
  have ht : timed x (bare g a b) (fun r => Z g r * fade v n q r) q = Z g q *
      ENNReal.ofReal (∫ t, (q x-t 0 x) * left v n q (t 0) ∂Marked.law g q a b) := by
    have hr := read_end g a b hq hu
      (A := fun r => Z g r * ENNReal.ofReal ((q x-r x) * left v n q r)) hf
      (fun r h₀ h₁ => mul_nonneg (sub_nonneg.mpr (h₁ x)) (left_mem hv hs n h₀ h₁ hu).1)
      (fun _ _ _ => rfl)
    rw [← hr]
    refine Marks.congr _ hq fun r _ h₁ => ?_
    rw [spend,ENNReal.ofReal_mul (sub_nonneg.mpr (h₁ x))]
    exact mul_left_comm ..
  rw [ht,mul_comm,ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
