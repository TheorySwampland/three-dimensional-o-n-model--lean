module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Budget.Primitive
import Mathlib.Tactic.Linarith

/-! The translated budget vanishes on growing flat windows.
At a fixed table the two endpoint errors are paid separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set MeasureTheory Filter
open scoped Topology

variable {M R : ℕ → ℝ → ℝ} {T e L t : ℕ → ℝ} {c q C a b : ℝ} {k : ℕ → ℕ}

theorem Budget.shifted (h : Budget M R T e c) (hab : a ≤ b) :
    ∀ᶠ j in atTop, ∀ x : ℝ, T j ≤ x + a →
      c * (∫ s in a..b, R j (x+s)) ≤ M j (x+b) - M j (x+a) + e j * (b-a) := by
  filter_upwards [h.bound] with j hj x hx
  rw [intervalIntegral.integral_comp_add_left]
  simpa only [add_sub_add_left_eq_sub] using hj _ _ hx (add_le_add_right hab x)

theorem Budget.diagonal (h : Budget M R T e c) (he : Tendsto e atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hk : Tendsto k atTop atTop)
    (hlate : ∀ᶠ i in atTop, T (k i) + 2 * L (k i) ≤ t i)
    (hw : Window.Flat (M ∘ k) (L ∘ k) t q) (hab : a ≤ b) :
    Tendsto (fun i => ∫ s in a..b, R (k i) (t i + s)) atTop (𝓝 0) := by
  have hl := hL.comp hk
  have ht (x : ℝ) : Tendsto (fun i => M (k i) (t i+x)) atTop (𝓝 q) := by
    refine hw.tendsto (u := fun i => t i + x) ?_
    simpa only [add_sub_cancel_left] using hl.eventually_ge_atTop |x|
  have hb := (((ht b).sub (ht a)).add ((he.comp hk).mul_const (b-a))).div_const c
  rw [sub_self,zero_mul,add_zero,zero_div] at hb
  refine squeeze_zero' (.of_forall fun i => intervalIntegral.integral_nonneg hab
    fun _ _ => h.nonneg _ _) ?_ hb
  filter_upwards [hk.eventually (h.shifted hab),hlate,hl.eventually_ge_atTop |a|] with i hi hu hv
  rw [le_div_iff₀ h.pos,mul_comm]
  change |a| ≤ L (k i) at hv
  exact hi (t i) (by linarith only [hu,hv,neg_le_abs a,abs_nonneg a])

theorem Budget.fixed (h : Budget M R T e c) (ht : Tendsto t atTop atTop)
    (hflat : ∀ A : ℝ, ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ u : ℝ, |u| ≤ A →
      |M j (t i + u) - q| ≤ C * e j) (hab : a ≤ b) :
    ∀ᶠ j in atTop, ∀ᶠ i in atTop,
      c * (∫ s in a..b, R j (t i+s)) ≤ (2*C + (b-a)) * e j := by
  filter_upwards [h.shifted hab,hflat (max |a| |b|)] with j hj hf
  filter_upwards [hf,ht.eventually_ge_atTop (T j-a)] with i hi hi'
  have ha := (abs_le.mp (hi a (le_max_left _ _))).1
  have hb := (abs_le.mp (hi b (le_max_right _ _))).2
  exact (hj (t i) (sub_le_iff_le_add.mp hi')).trans (by linarith only [ha,hb])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
