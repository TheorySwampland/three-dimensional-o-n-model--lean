module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Total
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Action
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Adding a field along a hidden axis to a wave tilt,
uniform-phase-diagram/center/pressure.md, (3) and (4). The variance bound for
visible readings is an explicit hypothesis. It is the output of the projection
of center-kernel/projection.md with a visible potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)
open Response (tilt level continuous_tilt)

variable {N : ℕ+} {T : Type} [Fintype T] [AddCommGroup T] {β : ℝ} {p : Site →+ T}
  {i j e a : Fin N}

/-- The variance bound for a visible reading in a field along `e`, with a visible
potential of small second derivative. -/
def WaveVariance (β : ℝ) (p : Site →+ T) (i j e : Fin N) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ w v : Wave (T × Fin 2),
    (∀ d u : T × Fin 2 → ℝ,
      |∑ l, d l * ∑ y, d y * ((w.slope y).slope l).value u| ≤ h / 4 * ∑ y, d y ^ 2) →
    covariance (fun σ => tilt β p e h σ + w.value (plane i j σ))
        (fun σ => v.value (plane i j σ)) (fun σ => v.value (plane i j σ)) ≤
      2 / h * mean (fun σ => tilt β p e h σ + w.value (plane i j σ))
        (fun σ => ∑ y, (v.slope y).value (plane i j σ) ^ 2)

/-- A second-order Taylor bound from an upper bound for the second derivative. -/
theorem taylor_le {g m s : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (m x) x)
    (hm : ∀ x, HasDerivAt m (s x) x) {z b : ℝ} (hz : 0 ≤ z)
    (hs : ∀ x, 0 ≤ x → x ≤ z → s x ≤ b) : g z ≤ g 0 + z * m 0 + b * z^2 / 2 := by
  have h1 (x : ℝ) (h0 : 0 ≤ x) (hx : x ≤ z) : m x ≤ m 0 + b * x := by
    have hd (y : ℝ) : HasDerivAt (fun y => m 0 + b * y - m y) (b - s y) y := by
      simpa using (((hasDerivAt_id' y).const_mul b).const_add (m 0)).fun_sub (hm y)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [(hd y).deriv]
        rw [interior_Icc] at hy
        exact sub_nonneg.mpr (hs y hy.1.le hy.2.le)
    have := hmono (Set.left_mem_Icc.mpr hz) (Set.mem_Icc.mpr ⟨h0, hx⟩) h0
    simp only [mul_zero, add_zero, sub_self] at this
    linarith only [this]
  have hd (y : ℝ) : HasDerivAt (fun y => g 0 + y * m 0 + b * y^2 / 2 - g y)
      (m 0 + b * y - m y) y := by
    have h2 : HasDerivAt (fun y : ℝ => b * y^2 / 2) (b * y) y := by
      refine (((hasDerivAt_pow 2 y).const_mul b).div_const 2).congr_deriv ?_
      push_cast
      ring
    simpa using ((((hasDerivAt_id' y).mul_const (m 0)).const_add (g 0)).fun_add h2).fun_sub (hg y)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [(hd y).deriv]
      rw [interior_Icc] at hy
      exact sub_nonneg.mpr (h1 y hy.1.le hy.2.le)
  have := hmono (Set.left_mem_Icc.mpr hz) (Set.right_mem_Icc.mpr hz) hz
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_div, sub_self] at this
  linarith only [this]

theorem covariance_self_nonneg {I : Type*} [Fintype I] {H F : (I → Spin N) → ℝ}
    (hH : Continuous H) (hF : Continuous F) : 0 ≤ covariance H F F := by
  have h := sq_mean_le hH hF
  simp only [covariance, ← sq]
  exact sub_nonneg.mpr h

theorem tilt_zero : tilt (N := N) β p e 0 = action β p := by
  funext σ
  simp [tilt]

omit [AddCommGroup T] in
theorem changes_plane (hai : a ≠ i) (haj : a ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (w : Wave (T × Fin 2)) :
    Changes a e (fun _ : T => (1:ℝ)) (fun σ => w.value (plane i j σ)) (fun _ => 0) := by
  intro t σ
  have h (z : ℝ) : plane i j (turn a e (fun _ : T => (1:ℝ)) z σ) = plane i j σ := by
    funext x
    unfold plane
    rcases axis_mem i j x.2 with hx | hx <;> rw [hx]
    · exact turn_other hai.symm hei.symm _ z σ x.1
    · exact turn_other haj.symm hej.symm _ z σ x.1
  simp only [h]
  exact hasDerivAt_const t _

/-- Without a field the hidden total spin has mean zero under a visible tilt. -/
theorem mean_total_zero (hae : a ≠ e) (hai : a ≠ i) (haj : a ≠ j) (hei : e ≠ i) (hej : e ≠ j)
    (w : Wave (T × Fin 2)) :
    mean (fun σ : T → Spin N => action β p σ + w.value (plane i j σ)) (total e) = 0 := by
  have h1 := Response.changes_tilt (h := 0) β p hae
  rw [tilt_zero] at h1
  have hc : Changes a e (fun _ : T => (1:ℝ))
      (fun σ : T → Spin N => action β p σ + w.value (plane i j σ)) (fun _ => 0) := fun t σ => by
    have := (h1 t σ).fun_add (changes_plane hai haj hei hej w t σ)
    simpa only [zero_mul, add_zero] using this
  have h2 := changes_transverse (a := a) (j := e) hae (fun _ : T => (1:ℝ)) (fun _ => 1)
  simp only [one_mul] at h2
  have hp : ∀ k : Fin N, projection (fun _ : T => (1:ℝ)) k = total k := fun k =>
    funext fun σ => (Response.total_eq k σ).symm
  rw [hp] at h2
  simp only [hp] at h2
  have hH : Continuous fun σ : T → Spin N => action β p σ + w.value (plane i j σ) :=
    (continuous_action β p).add (continuous_reading w i j)
  have h3 := variation hH continuous_const (continuous_total a T) (continuous_total e T).neg hc h2
  change mean _ (fun σ => -total e σ) = _ at h3
  rw [mean_neg] at h3
  simp only [mul_zero, mean_const hH 0, neg_zero, neg_eq_zero] at h3
  exact h3

/-- A field along a hidden axis increases the partition function of a visible tilt. -/
theorem partition_le_field (hae : a ≠ e) (hai : a ≠ i) (haj : a ≠ j) (hei : e ≠ i)
    (hej : e ≠ j) (w : Wave (T × Fin 2)) {h : ℝ} (hh : 0 ≤ h) :
    Real.log (partition fun σ : T → Spin N => action β p σ + w.value (plane i j σ)) ≤
      Real.log (partition fun σ => tilt β p e h σ + w.value (plane i j σ)) := by
  let H (σ : T → Spin N) : ℝ := action β p σ + w.value (plane i j σ)
  have hH : Continuous H := (continuous_action β p).add (continuous_reading w i j)
  have hS := continuous_total (N := N) e T
  have hg (x : ℝ) : HasDerivAt (fun s => -Real.log (partition fun σ => H σ + s * total e σ))
      (-mean (fun σ => H σ + x * total e σ) (total e)) x := (log_partition_deriv hH hS x).neg
  have hm (x : ℝ) : HasDerivAt (fun s => -mean (fun σ => H σ + s * total e σ) (total e))
      (-covariance (fun σ => H σ + x * total e σ) (total e) (total e)) x :=
    (mean_deriv hH hS hS x).neg
  have ht := taylor_le hg hm hh (b := 0) fun x _ _ => neg_nonpos.mpr
    (covariance_self_nonneg (hH.add (continuous_const.mul hS)) hS)
  simp only [zero_mul, add_zero, zero_div] at ht
  rw [mean_total_zero hae hai haj hei hej w, neg_zero, mul_zero, add_zero, neg_le_neg_iff] at ht
  refine ht.trans_eq (congrArg (fun F => Real.log (partition F)) (funext fun σ => ?_))
  unfold H tilt
  ring

variable {X : Type} {P : Finset X} {W : X → Finset T}
  {w : X → Wave (T × Fin 2)} {k : ℕ} {A r z h : ℝ}

/-- The sum of the smoothed window readings. -/
def reading (i j : Fin N) (P : Finset X) (w : X → Wave (T × Fin 2)) (r : ℝ) (σ : T → Spin N) : ℝ :=
  (Wave.total P fun x => (w x).smooth fun _ => r).value (plane i j σ)

omit [AddCommGroup T] in
theorem reading_eq (i j : Fin N) (P : Finset X) (w : X → Wave (T × Fin 2)) (r : ℝ)
    (σ : T → Spin N) : reading i j P w r σ =
      ∑ x ∈ P, ((w x).smooth fun _ => r).value (plane i j σ) := Wave.total_value P _ _

omit [AddCommGroup T] in
theorem continuous_window_reading (i j : Fin N) (P : Finset X) (w : X → Wave (T × Fin 2))
    (r : ℝ) : Continuous (reading i j P w r) := continuous_reading _ i j

/-- The variance of the sum in a field, with a small multiple of it in the action. -/
theorem covariance_reading_le (hV : WaveVariance β p i j e) (H : Windows P W w k A)
    (hA : 0 ≤ A) (hr : 0 < r) (hh : 0 < h) {x : ℝ} (hx : 0 ≤ x) (hxA : 8 * (x * A) ≤ r^2 * h) :
    covariance (fun σ => tilt β p e h σ + x * reading i j P w r σ) (reading i j P w r)
        (reading i j P w r) ≤ 2 / h * (P.card * (A / r)^2) := by
  let V := Wave.total P fun x => (w x).smooth fun _ => r
  have hs (d u : T × Fin 2 → ℝ) : |∑ l, d l * ∑ y, d y *
      (((V.scale x).slope y).slope l).value u| ≤ h / 4 * ∑ y, d y ^ 2 := by
    have he (y l : T × Fin 2) : (((V.scale x).slope y).slope l).value u =
        x * ((V.slope y).slope l).value u := by
      have h1 (u) : ((V.scale x).slope y).value u = ((V.slope y).scale x).value u := by
        rw [Wave.scale_slope, Wave.scale_value]
      rw [Wave.slope_congr h1, Wave.scale_slope]
    have h2 : ∑ l, d l * ∑ y, d y * (((V.scale x).slope y).slope l).value u =
        x * ∑ l, d l * ∑ y, d y * ((V.slope y).slope l).value u := by
      simp only [he, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, abs_mul, abs_of_nonneg hx]
    refine (mul_le_mul_of_nonneg_left (hessian_total_le H hA hr d u) hx).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hxA]
  have h3 := hV h hh (V.scale x) V hs
  simp only [Wave.scale_value] at h3
  have hc : Continuous fun σ : T → Spin N => tilt β p e h σ + x * V.value (plane i j σ) :=
    (continuous_tilt β p e h).add (continuous_const.mul (continuous_reading V i j))
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mean_le hc (continuous_finsetSum _ fun y _ => (continuous_reading _ i j).pow 2)
    fun σ => gradient_total_le H hr (plane i j σ)

/-- The exponential moment of the sum in a field. -/
theorem log_partition_reading_le (hV : WaveVariance β p i j e) (H : Windows P W w k A)
    (hA : 0 ≤ A) (hr : 0 < r) (hh : 0 < h) (hz : 0 ≤ z) (hzA : 8 * (z * A) ≤ r^2 * h) :
    Real.log (partition fun σ => tilt β p e h σ + z * reading i j P w r σ) ≤
      Real.log (partition (tilt (N := N) β p e h)) + z * mean (tilt β p e h) (reading i j P w r) +
        P.card * (z * (A / r))^2 / h := by
  have hH := continuous_tilt (N := N) β p e h
  have hF := continuous_window_reading (N := N) i j P w r
  have ht := taylor_le (log_partition_deriv hH hF) (mean_deriv hH hF hF) hz
    (b := 2 / h * (P.card * (A / r)^2)) fun x h0 hx => covariance_reading_le hV H hA hr hh h0
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hA) (by norm_num)).trans hzA)
  simp only [zero_mul, add_zero] at ht
  refine ht.trans_eq ?_
  congr 1
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
