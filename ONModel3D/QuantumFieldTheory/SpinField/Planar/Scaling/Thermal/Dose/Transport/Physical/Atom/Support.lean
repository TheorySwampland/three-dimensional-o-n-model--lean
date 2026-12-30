module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Nonnegative eigenvectors of a symmetric operator that keeps the cone. The support of
such a vector is invariant, and at the top of the spectrum the absolute value of a real
eigenvector is again an eigenvector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open Planar.Recovery.Plane.Arm.Collar (positive)
open Planar.Recovery.Plane.Arm.Product (cut cut_ae cut_adjoint)
open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "L" => Lp ℂ 2 μ

/-- The set where the real part of a function is positive. -/
@[expose] def support (y : L) : Set X := {z | 0 < (y z).re}

theorem support_measurable (y : L) : MeasurableSet (support y) :=
  measurableSet_lt measurable_const (Complex.measurable_re.comp (Lp.stronglyMeasurable y).measurable)

/-- Two orthogonal nonnegative functions have disjoint supports. -/
theorem cut_of_orthogonal {y g : L} (hy : y ∈ positive μ) (hg : g ∈ positive μ) (h : (⟪y, g⟫_ℂ).re = 0) :
    cut μ (support y) (support_measurable y) g = 0 := by
  have hi := L2.integrable_inner (𝕜 := ℂ) y g
  have hp : ∀ᵐ z ∂μ, (⟪y z, g z⟫_ℂ).re = (y z).re * (g z).re := by
    filter_upwards [hy, hg] with z h₁ h₂
    rw [RCLike.inner_apply']
    change (star (y z) * g z).re = _
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, h₂.2, mul_zero, sub_zero]
  have hz : ∫ z, (⟪y z, g z⟫_ℂ).re ∂μ = 0 := (integral_re hi).trans (by
    rw [L2.inner_def] at h
    exact h)
  have h₀ := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [hp, hy, hg] with z h₁ h₂ h₃
    change 0 ≤ (⟪y z, g z⟫_ℂ).re
    rw [h₁]
    exact mul_nonneg h₂.1 h₃.1) hi.re).mp hz
  apply Lp.ext
  filter_upwards [h₀, hp, hg, cut_ae μ _ (support_measurable y) g, Lp.coeFn_zero ℂ 2 μ] with z h₁ h₂ h₃ h₄ h₅
  rw [h₄, h₅]
  by_cases hm : z ∈ support y
  · rw [Set.indicator_of_mem hm]
    have h₆ : (y z).re * (g z).re = 0 := h₂.symm.trans h₁
    exact Complex.ext ((mul_eq_zero.mp h₆).resolve_left (show 0 < (y z).re from hm).ne') h₃.2
  · exact Set.indicator_of_notMem hm _

theorem cut_support {y : L} (hy : y ∈ positive μ) : cut μ (support y) (support_measurable y) y = y := by
  apply Lp.ext
  filter_upwards [hy, cut_ae μ _ (support_measurable y) y] with z h₁ h₂
  rw [h₂]
  by_cases hm : z ∈ support y
  · exact Set.indicator_of_mem hm _
  · rw [Set.indicator_of_notMem hm]
    exact (Complex.ext (le_antisymm (not_lt.mp (show ¬ 0 < (y z).re from hm)) h₁.1) h₁.2).symm

private theorem move {K : L →L[ℂ] L} (hs : K.adjoint = K) (x y : L) : ⟪x, K y⟫_ℂ = ⟪K x, y⟫_ℂ := by
  have h := K.adjoint_inner_left y x
  rw [hs] at h
  exact h.symm

/-- The support of a nonnegative eigenvector is invariant. -/
theorem support_commute [IsFiniteMeasure μ] {K : L →L[ℂ] L} (hk : Keeps K) (hs : K.adjoint = K) {y : L} (hy : y ∈ positive μ) {c : ℝ} (he : K y = (c : ℂ) • y) :
    Commute (cut μ (support y) (support_measurable y)) K := by
  set s := support y
  have ms := support_measurable y
  obtain ⟨-, -, h₃, h₄⟩ := cut_split (μ := μ) s ms
  have hm (A B : L →L[ℂ] L) : (A * B).adjoint = B.adjoint * A.adjoint := ContinuousLinearMap.adjoint_comp A B
  have h₀ : cut μ s ms * K * cut μ sᶜ ms.compl = 0 := by
    refine zero_of_positive fun x hx => ?_
    have hz := cut_positive sᶜ ms.compl x hx
    refine cut_of_orthogonal hy (hk _ hz) ?_
    change (⟪y, K (cut μ sᶜ ms.compl x)⟫_ℂ).re = 0
    rw [move hs, he, inner_smul_left, Complex.conj_ofReal]
    have h₁ : ⟪y, cut μ sᶜ ms.compl x⟫_ℂ = 0 := by
      have h₂ : cut μ s ms y = y := cut_support hy
      have h₅ : cut μ s ms (cut μ sᶜ ms.compl x) = 0 := DFunLike.congr_fun h₃ x
      have h₆ := (cut μ s ms).adjoint_inner_left (cut μ sᶜ ms.compl x) y
      rwa [cut_adjoint, h₂, h₅, inner_zero_right] at h₆
    rw [h₁, mul_zero]
    rfl
  have h₁ : cut μ sᶜ ms.compl * K * cut μ s ms = 0 := by
    have h := congrArg ContinuousLinearMap.adjoint h₀
    rw [hm, hm, hs, cut_adjoint, cut_adjoint, map_zero, ← mul_assoc] at h
    exact h
  change cut μ s ms * K = K * cut μ s ms
  calc
    cut μ s ms * K = cut μ s ms * K * (cut μ s ms + cut μ sᶜ ms.compl) := by rw [h₄, mul_one]
    _ = (cut μ s ms + cut μ sᶜ ms.compl) * K * cut μ s ms := by
      rw [mul_add, h₀, add_zero, add_mul, add_mul, h₁, add_zero]
    _ = _ := by rw [h₄, one_mul]

/-- The absolute value of a real function, as a change of sign. -/
theorem abs_exists {w : L} (hw : ∀ᵐ z ∂μ, (w z).im = 0) :
    ∃ s hs, sign s hs w ∈ positive μ ∧ sign s hs w + w ∈ positive μ ∧ sign s hs w - w ∈ positive μ := by
  let s : Set X := {z | 0 ≤ (w z).re}
  have ms : MeasurableSet s :=
    measurableSet_le measurable_const (Complex.measurable_re.comp (Lp.stronglyMeasurable w).measurable)
  have ha : ∀ᵐ z ∂μ, sign s ms w z = ((|(w z).re| : ℝ) : ℂ) := by
    filter_upwards [hw, cut_ae μ s ms w, cut_ae μ sᶜ ms.compl w,
      Lp.coeFn_sub (cut μ s ms w) (cut μ sᶜ ms.compl w)] with z h h₁ h₂ h₃
    refine (h₃.trans (by rw [Pi.sub_apply, h₁, h₂])).trans ?_
    by_cases hz : 0 ≤ (w z).re
    · have hz' : z ∈ s := hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_notMem (show z ∉ sᶜ from fun h => h hz'), sub_zero, abs_of_nonneg hz]
      exact Complex.ext rfl h
    · have hz' : z ∉ s := hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_mem (show z ∈ sᶜ from hz'), zero_sub,
        abs_of_neg (not_le.mp hz)]
      refine Complex.ext rfl ?_
      rw [Complex.neg_im, h, neg_zero, Complex.ofReal_im]
  refine ⟨s, ms, ?_, ?_, ?_⟩
  · filter_upwards [ha] with z h
    rw [h]
    exact ⟨abs_nonneg _, rfl⟩
  · filter_upwards [ha, hw, Lp.coeFn_add (sign s ms w) w] with z h h₀ h₁
    rw [h₁, Pi.add_apply, h, Complex.add_re, Complex.add_im, h₀, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [neg_abs_le (w z).re], add_zero 0⟩
  · filter_upwards [ha, hw, Lp.coeFn_sub (sign s ms w) w] with z h h₀ h₁
    rw [h₁, Pi.sub_apply, h, Complex.sub_re, Complex.sub_im, h₀, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [le_abs_self (w z).re], sub_zero 0⟩

theorem sign_norm (s : Set X) (ms : MeasurableSet s) (x : L) : ‖sign s ms x‖ = ‖x‖ := by
  have h (x : L) : ‖sign s ms x‖ ≤ ‖x‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [cut_ae μ s ms x, cut_ae μ sᶜ ms.compl x,
      Lp.coeFn_sub (cut μ s ms x) (cut μ sᶜ ms.compl x)] with z h₁ h₂ h₃
    have h₄ : sign s ms x z = s.indicator (⇑x) z - sᶜ.indicator (⇑x) z :=
      h₃.trans (by rw [Pi.sub_apply, h₁, h₂])
    rw [h₄]
    by_cases hz : z ∈ s <;> simp [hz]
  have h₁ : sign s ms (sign s ms x) = x := DFunLike.congr_fun (sign_square (μ := μ) s ms) x
  refine le_antisymm (h x) ?_
  have h₂ := h (sign s ms x)
  rwa [h₁] at h₂

/-- At the top of the spectrum the absolute value of an eigenvector is an eigenvector. -/
theorem abs_eigen {K : L →L[ℂ] L} (hk : Keeps K) (hs : K.adjoint = K) {w a : L} {c : ℝ} (hc : 0 ≤ c) (he : K w = (c : ℂ) • w) (hn : ‖a‖ = ‖w‖)
    (hb : ‖K a‖ ≤ c * ‖a‖) (h₁ : a + w ∈ positive μ) (h₂ : a - w ∈ positive μ) : K a = (c : ℂ) • a := by
  have hp := (inner_positive h₁ (hk _ h₂)).1
  have hr : (⟪a, K w⟫_ℂ).re = (⟪w, K a⟫_ℂ).re := by
    rw [move hs, ← inner_conj_symm, Complex.conj_re]
  rw [map_sub, inner_add_left, inner_sub_right, inner_sub_right, Complex.add_re, Complex.sub_re, Complex.sub_re,
    hr, he, inner_smul_right, inner_self_eq_norm_sq_to_K] at hp
  have h₃ : ((c : ℂ) * ((‖w‖ : ℂ) ^ 2)).re = c * ‖w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h₄ : c * ‖w‖ ^ 2 ≤ (⟪a, K a⟫_ℂ).re := by
    change 0 ≤ _ + ((⟪w, K a⟫_ℂ).re - ((c : ℂ) * ((‖w‖ : ℂ) ^ 2)).re) at hp
    rw [h₃] at hp
    linarith
  have h₅ := norm_sub_sq (𝕜 := ℂ) (K a) ((c : ℂ) • a)
  have h₆ : RCLike.re ⟪K a, (c : ℂ) • a⟫_ℂ = c * (⟪a, K a⟫_ℂ).re := by
    rw [inner_smul_right, ← inner_conj_symm]
    change ((c : ℂ) * (starRingEnd ℂ) ⟪a, K a⟫_ℂ).re = _
    rw [Complex.re_ofReal_mul, Complex.conj_re]
  have h₇ : ‖K a‖ ^ 2 ≤ c ^ 2 * ‖a‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h₈ : ‖(c : ℂ) • a‖ ^ 2 = c ^ 2 * ‖a‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc, mul_pow]
  rw [h₆, h₈] at h₅
  rw [hn] at h₅ h₇
  have h₉ : ‖K a - (c : ℂ) • a‖ ^ 2 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h₄ hc]
  exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₉ (sq_nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
