module

public import UniqueCFT.Entropy.Loop.Corner.Force
import Mathlib.Tactic.Linarith

/-! A shrinking patch eventually misses the finite set of lattice sites
near the root for each orientation, uniformly in the other conditions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

def patch (p d : ℝ) := {z : ℂ | -2*p ≤ z.re ∧ z.re < 0 ∧ -2*p*tan d ≤ z.im ∧ z.im < 0}

theorem measurable_patch (p d : ℝ) : MeasurableSet (patch p d) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_lt Complex.measurable_im measurable_const)))

private theorem avoid_patch {p : ℝ} (hp : 0 < p) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) (a : Circle) :
    ∀ᶠ n in atTop, condition (patch p (d n)) 0 a = ∅ := by
  have ht : Tendsto (fun n => tan (d n)) atTop (𝓝 0) := by
    simp_rw [tan_eq_sin_div_cos]
    simpa only [Function.comp_def,sin_zero,cos_zero,zero_div,Pi.div_def] using
      ((continuous_sin.tendsto 0).comp hd).div ((continuous_cos.tendsto 0).comp hd)
        (by simp)
  have ht' : Tendsto (fun n => -2*p*tan (d n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (-2*p)
  let W := sites (a,0) (Metric.ball (0:ℂ) (5*p))
  have hu : ∀ᶠ n in atTop, ∀ i ∈ W, rotation a (embed i) ∉ patch p (d n) := by
    apply (eventually_all_finset _).mpr
    intro i _
    by_cases hi : (rotation a (embed i)).im < 0
    · filter_upwards [ht'.eventually (lt_mem_nhds hi)] with n hn h
      exact hn.not_ge h.2.2.1
    exact Eventually.of_forall fun _ h => hi h.2.2.2
  filter_upwards [hu,ht'.eventually (lt_mem_nhds (by linarith only [hp] : -2*p < 0))] with n hn h
  apply Set.eq_empty_of_forall_notMem
  intro i hi
  change 0 + rotation a (embed i) ∈ patch p (d n) at hi
  rw [zero_add] at hi
  refine hn i ?_ hi
  rw [mem_sites (window_ball _ _).bounded,position,add_zero,Metric.mem_ball,dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  rw [abs_of_neg hi.2.1,abs_of_neg hi.2.2.2]
  linarith only [hi.1,hi.2.2.1,h,hp]

theorem patch_limit (hs : StripEntropy S M) {p : ℝ} (hp : 0 < p) {d : ℕ → ℝ}
    (hd : Tendsto d atTop (𝓝 0)) {D : ℕ → Set ℂ} (hm : ∀ n, MeasurableSet (D n)) :
    Tendsto (fun n => inside S (D n ∪ patch p (d n)) 0 - inside S (D n) 0) atTop (𝓝 0) := by
  let f (n : ℕ) (a : Circle) :=
    lower S (condition (D n ∪ patch p (d n)) 0 a) - lower S (condition (D n) 0 a)
  have hi (n : ℕ) := integrable_lower hs.site ((hm n).union (measurable_patch p (d n))) 0
  have hj (n : ℕ) := integrable_lower hs.site (hm n) 0
  have h : Tendsto (fun n => ∫ a, f n a ∂orientation) atTop (𝓝 (∫ _ : Circle, (0:ℝ) ∂orientation)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M+M)
      (fun n => ((hi n).sub (hj n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with a
      unfold f
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_eq_abs]
        exact lower_bound hs.site _
      rw [Real.norm_eq_abs]
      exact lower_bound hs.site _
    refine Eventually.of_forall fun a => tendsto_const_nhds.congr' ?_
    filter_upwards [avoid_patch hp hd a] with n hn
    have he : condition (D n ∪ patch p (d n)) 0 a = condition (D n) 0 a := by
      change condition (D n) 0 a ∪ condition (patch p (d n)) 0 a = _
      rw [hn,union_empty]
    simp only [f,he,sub_self]
  simp only [integral_zero] at h
  exact h.congr' (Eventually.of_forall fun n => integral_sub (hi n) (hj n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Cap
end
