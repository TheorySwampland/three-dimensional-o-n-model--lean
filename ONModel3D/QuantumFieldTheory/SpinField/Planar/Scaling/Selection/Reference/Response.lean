module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Zero-source and first-order tuning.

Use `margin` after fixing the block scale. The same working radius can
then be used at every depth. The two theorems take separate chains so
the even and odd sectors can use different Banach spaces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary Tuning

variable {m : ℕ} {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain ℝ V E} {C K r ρ s δ a u : ℝ}

/-- Solve the zero-source system from local derivative data and the
microscopic change at the origin. -/
theorem zero_source (h : Stable D ρ C) (k : Margin C K r ρ s δ a)
    {U : E 0 → V 0} {T : ∀ j : Fin m, V j.castSucc → V j.succ}
    {DU : E 0 → E 0 →L[ℝ] V 0} {DT : ∀ j : Fin m, V j.castSucc → V j.castSucc →L[ℝ] V j.succ}
    (hu : Regular U DU r K) (ht : ∀ j, Regular (T j) (DT j) r K)
    (h0 : ‖U 0‖ ≤ a) (hj : ‖DU 0 - D.B 0‖ ≤ a)
    (hn : ∀ j, T j 0 = 0) (hd : ∀ j, D.A j = DT j 0) :
    ∃ b x, Background D U T b x ∧
      ‖b‖ ≤ min s (2 * (budget C * ‖U 0‖)) ∧
      ∀ i, ‖x i‖ ≤ ‖ρ‖^i.val * min s (2 * (budget C * ‖U 0‖)) := by
  refine background h U T k.radius.le k.nonneg k.inverse
    ((mul_le_mul_of_nonneg_left h0 h.budget_nonneg).trans k.start) hn ?_ ?_
  · intro x hx y hy
    exact (residual hu k.domain hj hx hy).trans
      (mul_le_mul_of_nonneg_right k.input (norm_nonneg _))
  · intro j x hx y hy
    have he : ‖DT j 0 - D.A j‖ ≤ 0 := by rw [hd, sub_self, norm_zero]
    have hm := residual (ht j) k.domain he hx hy
    rw [add_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right k.layer (norm_nonneg _))

/-- First variation on all test directions at once. The local derivative
changes can be estimated from the preceding background by `sector`.
The comparison source need only obey a pointwise seminorm bound. -/
theorem first_order (h : Stable D ρ C) (k : Margin C K r ρ s δ a)
    (hu : u ≠ 0) (hs : ‖u‖ ≤ 1) {J : E 0 →L[ℝ] V 0}
    {L A : ∀ j : Fin m, V j.castSucc →L[ℝ] V j.succ}
    (hj : ‖J - D.B 0‖ ≤ K*s+a) (ha : ∀ j, D.A j = u • A j)
    (hl : ∀ j, ‖L j - A j‖ ≤ K * (‖ρ‖ ^ j.val * s))
    {F : Type*} [AddCommGroup F] [Module ℝ F] (Y : F →ₗ[ℝ] (∀ i, V i))
    (hy : ∀ f (j : Fin m), Y f j.succ = A j (Y f j.castSucc))
    (p : F → ℝ) (hp : ∀ f i, ‖Y f i‖ ≤ ‖u‖ ^ (m - i.val) * p f) :
    ∃ (b : F →ₗ[ℝ] E 0) (v : F →ₗ[ℝ] (∀ i, V i)), ∀ f,
      v f 0 = J (b f) ∧
      (∀ j : Fin m, v f j.succ = L j (v f j.castSucc)) ∧
      ‖b f‖ ≤ price C δ * p f * ‖u‖ ^ m ∧
      ∀ i, ‖v f i - Y f i‖ ≤ price C δ * p f * ‖u‖ ^ (m - i.val) * ‖ρ‖ ^ i.val := by
  have he (j : Fin m) : ‖u • L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ := by
    rw [ha, ← smul_sub, norm_smul, Fin.val_succ, pow_succ]
    refine (mul_le_of_le_one_left (norm_nonneg _) hs).trans ((hl j).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left k.layer (pow_nonneg (norm_nonneg ρ) j.val)]
  obtain ⟨b, v, hv⟩ := physical h hu k.nonneg k.inverse (hj.trans k.input) ha he Y hy
  refine ⟨b, v, fun f => ?_⟩
  obtain ⟨hz, ht, hb, hw⟩ := hv f
  have h0 : 0 ≤ p f := by
    simpa using (norm_nonneg _).trans (hp f (Fin.last m))
  have hc := h.budget_nonneg
  have hn := mul_le_mul_of_nonneg_left (source_bound hu h0 (hp f))
    (show 0 ≤ price C δ by unfold price; positivity)
  refine ⟨hz, ht, hb.trans ?_, fun i => (hw i).trans ?_⟩
  · rw [mul_comm (‖u‖ ^ m)]
    exact mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg _) _)
  · refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hn (pow_nonneg (norm_nonneg ρ) i.val))
      (pow_nonneg (norm_nonneg u) (m - i.val))).trans ?_
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
