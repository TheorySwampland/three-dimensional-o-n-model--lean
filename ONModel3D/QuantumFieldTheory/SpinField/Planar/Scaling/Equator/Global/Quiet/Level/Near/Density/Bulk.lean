module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bulk density and its field reading, allowing a null set in
pointwise exhaustion. The sum of the two reflected halves realizes
every even upper density. A common puncture can then be inserted
for transformations through inversion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density

open Critical Filter MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Polar (doubled)
open Sphere.Probe (trim trim_compact trim_eventual punctured sum_window)
open Collision.Mirror (reflect reflect_apply point window_reflect)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A B : ℝ} {F G : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {f g : ℕ → RealTest}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

structure Series (Δ A : ℝ) (F : Point 2 → ℝ) (f : ℕ → RealTest) : Prop where
  window : ∀ n, Window (f n)
  le : ∀ n x, f n x ≤ A * Sphere.weight (3-Δ) x
  limit : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))

def Bulk (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (F : Point 2 → ℝ) (X : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∃ A f, Series Δ A F f ∧ Tendsto (fun n => reading hu (f n)) atTop (𝓝 X)

theorem Series.abs (h : Series Δ A F f) (n x) :
    |f n x| ≤ A * Sphere.weight (3-Δ) x := by
  rw [abs_of_nonneg ((h.window n).2 x)]
  exact h.le _ _

theorem Series.close (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Series Δ A F f) (h' : Series Δ B F g) :
    Tendsto (fun n => reading hu (f n) - reading hu (g n)) atTop (𝓝 0) := by
  let k := fun n => f n - g n
  have hb (n x) : |k n x| ≤ (A+B)*Sphere.weight (3-Δ) x := by
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (h.abs n x) (h'.abs n x))
  have hl : ∀ᵐ x : Point 2, Tendsto (fun n => k n x) atTop (𝓝 0) := by
    filter_upwards [h.limit,h'.limit] with x hx hy
    simpa only [sub_self] using! hx.sub hy
  have hk : ∀ᵐ x : Point 2 × Point 2, Tendsto (fun n =>
      Collision.powerKernel Δ x.1 x.2 * k n x.1 * k n x.2) atTop (𝓝 0) := by
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with x hx hy
    simpa only [mul_zero] using (hx.const_mul (Collision.powerKernel Δ x.1 x.2)).mul hy
  have he : Tendsto (fun n => energy Δ (k n)) atTop (𝓝 0) := by
    simpa only [integral_zero] using! tendsto_integral_of_dominated_convergence
      (fun x => (A+B)^2 * Sphere.envelope Δ x)
      (fun n => (dominated_integrable hΔ (k n).continuous.measurable (hb n)).aestronglyMeasurable)
      ((Sphere.envelope_integrable hΔ).const_mul _) (fun n => .of_forall (dominated_le hΔ.1 (hb n))) hk
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := (continuous_sqrt.tendsto _).comp he
  rw [sqrt_zero] at hs
  exact hs.congr fun n => by rw [Function.comp_apply,reading_sub,← reading_sq hu,sqrt_sq (norm_nonneg _)]

theorem Bulk.limit (h : Bulk hu F X) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hf : Series Δ A F f) :
    Tendsto (fun n => reading hu (f n)) atTop (𝓝 X) := by
  obtain ⟨B,g,hg,hl⟩ := h
  simpa only [sub_add_cancel,zero_add] using (hf.close hu hΔ hg).add hl

theorem Bulk.positive (h : Bulk hu F X) : Ward.Positive hu X := by
  obtain ⟨A,f,hf,hl⟩ := h
  exact (Ward.Positive.closed hu).mem_of_tendsto hl
    (.of_forall fun n => Ward.Positive.window hu (hf.window n))

theorem trim_le {x : Point 2} (h : 0 ≤ F x) (n : ℕ) : trim F 0 n x ∈ Icc (0:ℝ) (F x) := by
  unfold trim
  exact ⟨mul_nonneg (mul_nonneg h (smoothTransition.nonneg _)) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (mul_nonneg h (smoothTransition.nonneg _))
      (smoothTransition.le_one _)).trans (mul_le_of_le_one_right h (smoothTransition.le_one _))⟩

theorem puncture (hF : ContDiff ℝ ∞ F) (h : Upper (3-Δ) A F) :
    Series Δ A F (punctured hF 0) := by
  refine ⟨fun n => ⟨trim_compact _ _ _,fun x => (trim_le (h.nonneg x) n).1⟩,
    fun n x => (trim_le (h.nonneg x) n).2.trans (h.le x),?_⟩
  have he : ∀ᵐ x : Point 2, x ≠ 0 := by simp [ae_iff]
  filter_upwards [he] with x hx
  exact tendsto_const_nhds.congr' (EventuallyEq.symm (trim_eventual F hx))

theorem double (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (he : ∀ x, F (point 0 x) = F x) (hx : DensityReads hu (future.indicator F) X) :
    Bulk hu F (doubled hz X) := by
  let a := h.cut
  refine ⟨A+A,fun n => a n + reflect 0 (a n),⟨fun n =>
    sum_window (h.exhaust.window n) (window_reflect (h.exhaust.window n) 0),?_,?_⟩,?_⟩
  · intro n x
    rw [add_apply,reflect_apply,add_mul]
    exact add_le_add (h.exhaust.le n _) ((h.exhaust.le n _).trans_eq
      (congrArg (A * ·) (Sphere.reflection_weight _ x)))
  · filter_upwards [Sphere.ae_off_plane] with x hx
    have h₁ : point 0 x 0 = -x 0 := by simp [Collision.Mirror.point_apply]
    have h₂ : future.indicator F x + future.indicator F (point 0 x) = F x := by
      rcases hx.lt_or_gt with h₃|h₃
      · have hp : point 0 x ∈ future := by change 0 < point 0 x 0; rw [h₁]; exact neg_pos.mpr h₃
        rw [indicator_of_notMem (show x ∉ future from h₃.not_gt),indicator_of_mem hp,zero_add,he]
      have hp : point 0 x ∉ future := by change ¬ 0 < point 0 x 0; rw [h₁]; exact (neg_neg_of_pos h₃).not_gt
      rw [indicator_of_mem (show x ∈ future from h₃),indicator_of_notMem hp,add_zero]
    have ht := (h.exhaust.tendsto x).add (h.exhaust.tendsto (point 0 x))
    rw [h₂] at ht
    exact ht
  refine (((Polar.doubled_continuous hz).tendsto _).comp (hx.limit hΔ h.exhaust)).congr fun n => ?_
  rw [show reading hu (a n + reflect 0 (a n)) = reading hu (a n) + reading hu (reflect 0 (a n))
    from map_add (Stack.readLinear hu) _ _]
  refine congrArg (reading hu (a n) + ·) (Lp.ext ?_)
  refine (Lp.coeFn_compMeasurePreserving _ hz).trans
    ((hz.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (a n))).trans ?_)
  refine EventuallyEq.trans (.of_forall fun w => ?_) (reading_ae hu _).symm
  exact congrArg (c * ·) (zeroMirror_component w 0 (a n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Density
end
