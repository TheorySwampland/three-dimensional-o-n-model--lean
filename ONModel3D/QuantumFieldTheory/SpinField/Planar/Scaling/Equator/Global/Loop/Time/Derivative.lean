module

public import UniqueCFT.Selection.Loop.Shift
public import UniqueCFT.Selection.PotentialTime
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-! Joint differentiation in logarithmic time and log aperture. On the
diagonal the exponential kernel has a cusp. Only the single time equal
to the center is excluded when taking the pointwise derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set ContinuousLinearMap
open UniqueCFT.Selection
open UniqueCFT.Selection.Loop (Weighted smooth kernel_shift)
open scoped Topology

def average (α : ℝ) (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :=
  smooth α (fun u => F (u, w.2)) w.1

def density (α : ℝ) (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (u : ℝ) :=
  timeKernel α (u - w.1) * F (u, w.2)

def differential (α : ℝ) (F A : ℝ × ℝ → ℝ) (w : ℝ × ℝ) (u : ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  (timeKernel α (u - w.1) * A (u, w.2)) • snd ℝ ℝ ℝ +
    (centerRate α w.1 u * F (u, w.2)) • fst ℝ ℝ ℝ

variable {α r : ℝ} {F A : ℝ × ℝ → ℝ} {w : ℝ × ℝ}

theorem average_eq (α : ℝ) (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) :
    average α F w = ∫ u, density α F w u := by
  rw [← integral_add_left_eq_self (density α F w) w.1]
  simp only [average, smooth, density, add_sub_cancel_left]

theorem integrable_density (hi : Weighted α (fun u => F (u,w.2)) w.1) :
    Integrable (density α F w) := by
  unfold Weighted at hi
  have hh := hi.comp_add_left (-w.1)
  change Integrable (fun u => timeKernel α (u - w.1) * F (u, w.2))
  simpa only [sub_eq_neg_add, add_neg_cancel_left] using hh

theorem point_derivative {u : ℝ} (hu : u ≠ w.1)
    (hd : HasDerivAt (fun z => F (u,z)) (A (u,w.2)) w.2) :
    HasFDerivAt (fun v => density α F v u) (differential α F A w u) w := by
  have hk := (centerRate.hasDerivAt α hu).comp_hasFDerivAt w
    (hasFDerivAt_fst (𝕜 := ℝ) (p := w))
  have hv := hd.comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
  convert hk.mul hv using 1
  · rfl
  · simp only [differential, Function.comp_apply, smul_smul]
    rw [mul_comm (F (u, w.2))]

theorem measurable_differential (α : ℝ)
    (hf : Measurable fun u => F (u,w.2)) (ha : Measurable fun u => A (u,w.2)) :
    StronglyMeasurable (differential α F A w) := by
  have ht := (continuous_timeKernel α).measurable.comp (measurable_id'.sub_const w.1)
  exact ((ht.mul ha).stronglyMeasurable.smul_const (snd ℝ ℝ ℝ)).add
    (((centerRate.measurable α w.1).mul hf).stronglyMeasurable.smul_const (fst ℝ ℝ ℝ))

private theorem increment (hα : 0 < α) (hr : 0 < r) {v : ℝ × ℝ} {u g : ℝ}
    (hv : v.1 ∈ Metric.ball w.1 1) (hz : v.2 ∈ Metric.ball w.2 r)
    (hd : ∀ z ∈ Metric.ball w.2 r, HasDerivAt (fun y => F (u,y)) (A (u,z)) z)
    (hg : ∀ z ∈ Metric.ball w.2 r, ‖A (u,z)‖ ≤ g) :
    ‖density α F v u - density α F w u‖ ≤
      (exp α * (timeKernel α (u-w.1) * g) +
        α * exp α * |density α F w u|) * ‖v-w‖ := by
  have hw := Metric.mem_ball_self hr (x := w.2)
  have ha : 0 ≤ g := (norm_nonneg _).trans (hg _ hw)
  have hs : ‖v.1-w.1‖ ≤ ‖v-w‖ := le_max_left _ _
  have hx : ‖v.2-w.2‖ ≤ ‖v-w‖ := le_max_right _ _
  have ha' : ‖F (u,v.2) - F (u,w.2)‖ ≤ g * ‖v-w‖ :=
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y => F (u,y)) (f' := fun y => A (u,y))
      (fun _ h => (hd _ h).hasDerivWithinAt) hg (convex_ball _ _) hw hz).trans
      (mul_le_mul_of_nonneg_left hx ha)
  have hk : timeKernel α (u-v.1) ≤ exp α * timeKernel α (u-w.1) := by
    have ht := kernel_shift hα (s := v.1-w.1) (A := 1)
      (by rw [← Real.dist_eq]; exact (Metric.mem_ball.mp hv).le) (u-w.1)
    rwa [sub_sub_sub_cancel_right, mul_one] at ht
  have he := (lipschitzOnWith_iff_norm_sub_le.mp (timeKernel_lipschitz hα w.1 u (F (u,w.2))))
    hv (Metric.mem_ball_self zero_lt_one)
  have ht : 0 ≤ α * exp α * |timeKernel α (u-w.1) * F (u,w.2)| := by positivity
  rw [Real.coe_nnabs, abs_of_nonneg ht] at he
  rw [← dist_eq_norm]
  refine (dist_triangle _ (timeKernel α (u-v.1) * F (u,w.2)) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  rw [add_mul]
  refine add_le_add ?_ (he.trans (mul_le_mul_of_nonneg_left hs ht))
  rw [density, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (timeKernel_nonneg hα _),
    ← mul_assoc, mul_assoc (exp α * _)]
  exact mul_le_mul hk ha' (norm_nonneg _) (mul_nonneg (exp_pos _).le (timeKernel_nonneg hα _))

/-- Time and angle are differentiated together. The envelope bounds
only the angular derivative. The potential itself only needs one
exponentially integrable slice. -/
theorem differentiated (hα : 0 < α) (hr : 0 < r) {g : ℝ → ℝ}
    (hf : ∀ z ∈ Metric.ball w.2 r, Measurable fun u => F (u,z))
    (ha : Measurable fun u => A (u,w.2))
    (hi : Weighted α (fun u => F (u,w.2)) w.1)
    (hg : Integrable fun u => timeKernel α (u-w.1) * g u)
    (hd : ∀ u z, z ∈ Metric.ball w.2 r → HasDerivAt (fun y => F (u,y)) (A (u,z)) z)
    (hb : ∀ u z, z ∈ Metric.ball w.2 r → ‖A (u,z)‖ ≤ g u) :
    Integrable (differential α F A w) ∧
      HasFDerivAt (average α F) (∫ u, differential α F A w u) w := by
  let s : Set (ℝ × ℝ) := Metric.ball w.1 1 ×ˢ Metric.ball w.2 r
  have hs : s ∈ 𝓝 w :=
    prod_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one) (Metric.ball_mem_nhds _ hr)
  have hw := Metric.mem_ball_self hr (x := w.2)
  have hj := integrable_density (F := F) (w := w) hi
  have hm : ∀ v ∈ s, AEStronglyMeasurable (density α F v) volume := by
    intro v hv
    exact (((continuous_timeKernel α).measurable.comp (measurable_id'.sub_const v.1)).mul
      (hf _ hv.2)).aestronglyMeasurable
  have hn : ∀ᵐ u : ℝ, u ≠ w.1 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton _
  have hv := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (F := density α F) (F' := differential α F A w) hs hm hj
    (measurable_differential α (w := w) (F := F) (A := A) (hf _ hw) ha).aestronglyMeasurable
    (.of_forall fun u v h => increment hα hr (w := w) h.1 h.2 (hd u) (hb u))
    ((hg.const_mul (exp α)).add (hj.abs.const_mul (α * exp α)))
    (hn.mono fun u h => point_derivative (w := w) (F := F) (A := A) h (hd u _ hw))
  exact ⟨hv.1, hv.2.congr_of_eventuallyEq (.of_forall (average_eq α F))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
