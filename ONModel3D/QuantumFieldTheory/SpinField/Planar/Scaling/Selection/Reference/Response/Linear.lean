module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Equation
import Mathlib.Tactic.Positivity

/-! Simultaneous linear solution for all normalized targets. Uniform
operator bounds are obtained before specializing to a test space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)] [∀ i, CompleteSpace (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, CompleteSpace (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ : ℝ}
  {J : E 0 →L[𝕜] V 0} {L : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ}

def price (C δ : ℝ) := 2 * budget C * max 1 δ

theorem linear (h : Stable D ρ C) (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hj : ‖J - D.B 0‖ ≤ δ) (hl : ∀ j, ‖L j - D.A j‖ ≤ ‖ρ‖ ^ j.succ.val * δ) :
    ∃ (b : (∀ i, V i) →ₗ[𝕜] E 0) (w : (∀ i, V i) →ₗ[𝕜] (∀ i, V i)),
      ∀ y, ‖b y‖ ≤ price C δ * ‖y‖ ∧
        (∀ i, ‖w y i‖ ≤ ‖ρ‖ ^ i.val * (price C δ * ‖y‖)) ∧
        ((∀ j : Fin m, y j.succ = D.A j (y j.castSucc)) → Normalized D J L y (b y) (w y)) := by
  have he (j : Fin m) : ‖(L - D.A) j‖ ≤ ‖ρ‖ * δ := by
    refine (hl j).trans (mul_le_mul_of_nonneg_right ?_ hd)
    rw [Fin.val_succ, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h.small)
  let N := (change ρ (J - D.B 0) (L - D.A)).mkContinuous δ (change_bound h.unit h.small hd hj he)
  have hn : ‖N‖ ≤ δ := N.opNorm_le_bound hd (change_bound h.unit h.small hd hj he)
  have hp := h.budget_nonneg
  obtain ⟨R, hr, hs⟩ := h.linear N ((mul_le_mul_of_nonneg_left hn hp).trans hm)
  let a := forcing ρ (L - D.A)
  let X := R.toLinearMap.comp a
  let b := (LinearMap.fst 𝕜 (E 0) (∀ i, V i)).comp X
  let w := (scale ρ).comp ((LinearMap.snd 𝕜 (E 0) (∀ i, V i)).comp X)
  refine ⟨b, w, fun y => ?_⟩
  have ha : ‖a y‖ ≤ max 1 δ * ‖y‖ := forcing_bound h.unit (H := L - D.A) hl y
  have hx : ‖X y‖ ≤ price C δ * ‖y‖ := by
    refine (R.le_opNorm (a y)).trans ((mul_le_mul hr ha (norm_nonneg _) (by positivity)).trans ?_)
    rw [price, ← mul_assoc]
  exact ⟨(norm_fst_le _).trans hx, fun i => (scaled ρ (X y) i).trans
    (mul_le_mul_of_nonneg_left hx (pow_nonneg (norm_nonneg _) _)),
    fun hy => normalized h.unit y hy (X y) (hs (a y)).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
