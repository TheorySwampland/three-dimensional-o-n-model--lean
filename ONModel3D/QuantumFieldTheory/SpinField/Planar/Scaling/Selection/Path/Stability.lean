module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Stationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability in the initial table for exact solutions on a common
control. A short length suffices for uniqueness at the output weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {A : Operator E T} {u v : ℝ → E} {C d : ℝ}
    {Z Y : ∀ r, ℝ → T r} {a b : ℝ → E}

theorem Travel.integral_sub {L M : ℝ → E →L[ℝ] F} (h : Travel v u)
    (hL : ContinuousOn L (Icc 0 1)) (hM : ContinuousOn M (Icc 0 1))
    {H : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, ‖L y - M y‖ ≤ C * H y)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(∫ y in (0 : ℝ)..t, L y (u y)) - (∫ y in (0 : ℝ)..t, M y (u y))‖ ≤
      C * (∫ y in (0 : ℝ)..t, ‖u y‖ * H y) := by
  have hs : uIcc 0 t ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl ht.2
  rw [← intervalIntegral.integral_sub ((h.integrable_apply hL).mono_set hs)
    ((h.integrable_apply hM).mono_set hs), ← intervalIntegral.integral_const_mul]
  have hi := h.integrable.norm.mul_continuousOn (show ContinuousOn H (uIcc 0 1) by
    rwa [uIcc_of_le zero_le_one])
  apply intervalIntegral.norm_integral_le_of_norm_le ht.1 _ ((hi.const_mul C).mono_set hs)
  refine Eventually.of_forall fun y hy => ?_
  rw [← sub_apply, mul_comm ‖u y‖, ← mul_assoc]
  exact (L y - M y).le_of_opNorm_le_of_le (hb y ⟨hy.1.le, hy.2.trans ht.2⟩) le_rfl

namespace Operator.Solves

theorem stability (h : A.Solves u Z a) (h' : A.Solves u Y b) (hA : A.Bounds C)
    (hv : Travel v u) (hc : 0 < C) (hs : 16 * C * Travel.length u < 1)
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, ‖Z r 0 - Y r 0‖ ≤ d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Z 1 t - Y 1 t‖ ≤ 8 * d ∧
      ‖(a t - a 0) - (b t - b 0)‖ ≤ C * (Travel.length u * (8 * d)) := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hd₀ := (norm_nonneg _).trans (hd 1 h1)
  let H (r y : ℝ) := ‖Z r y - Y r y‖
  have he (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : ContinuousOn (H r) (Icc 0 1) :=
    ((h.continuous r hr).sub (h'.continuous r hr)).norm
  obtain ⟨B, hB⟩ := h.bounded
  obtain ⟨B', hB'⟩ := h'.bounded
  have hu : ∀ y ∈ Icc (0 : ℝ) 1, H 1 y ≤ 8 * d := by
    refine table_bound_rate hd₀ (hv.clock hc hs) he (B := B+B')
      (fun r hr y hy => ⟨norm_nonneg _, (norm_sub_le _ _).trans
        (add_le_add (hB r hr y hy) (hB' r hr y hy))⟩) ?_
    intro r hr s hs' y hy
    have hm : s ∈ Ioc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.le.trans hr.2⟩
    have hi := hv.integral_sub (C := C / (r - s))
      (h.response hA hr hs') (h'.response hA hr hs') (he s hm)
      (fun z hz => (A.convex s hm).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hA.table r hr s hs' w hw).1) (fun w hw => (hA.table r hr s hs' w hw).2)
        (h'.mem s hm z hz) (h.mem s hm z hz)) hy
    unfold H
    rw [h.table r hr s hs' y hy, h'.table r hr s hs' y hy, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (hd r hr) hi)
  refine ⟨hu t ht, ?_⟩
  rw [h.drift t ht, h'.drift t ht, add_sub_cancel_left, add_sub_cancel_left]
  have hi := hv.integral_sub (C := C) (h.feedback hA) (h'.feedback hA) (he 1 h1)
    (fun z hz => (A.convex 1 h1).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => (hA.drift w hw).1) (fun w hw => (hA.drift w hw).2)
      (h'.mem 1 h1 z hz) (h.mem 1 h1 z hz)) ht
  exact hi.trans (mul_le_mul_of_nonneg_left
    (hv.integral_bound (he 1 h1) hu ht (by positivity)) hc.le)

theorem unique (h : A.Solves u Z a) (h' : A.Solves u Y b) (hA : A.Bounds C)
    (hv : Travel v u) (hc : 0 < C) (hs : 16 * C * Travel.length u < 1)
    (hd : ∀ r ∈ Ioc (0 : ℝ) 1, Z r 0 = Y r 0) (h₀ : a 0 = b 0) :
    EqOn (Z 1) (Y 1) (Icc 0 1) ∧ EqOn a b (Icc 0 1) := by
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := h.stability h' hA hv hc hs
    (d := 0) (fun r hr => by rw [hd r hr]; simp) ht
  simp only [h₀, mul_zero] at he
  exact ⟨fun t ht => sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (he t ht).1 (norm_nonneg _))),
    fun t ht => sub_left_inj.mp (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (he t ht).2 (norm_nonneg _))))⟩

end Operator.Solves
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
