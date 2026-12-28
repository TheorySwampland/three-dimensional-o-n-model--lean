module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Weight
import Mathlib.Tactic.Ring

/-! Zero-source weights. The perturbation in each layer is the
difference between the original map and its chosen linear part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Boundary

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {C δ r : ℝ}

/-- Actual trajectory with a tunable microscopic input and vanishing
terminal low modes. -/
structure Background (D : Chain 𝕜 V E) (U : E 0 → V 0)
    (T : ∀ j : Fin m, V j.castSucc → V j.succ) (b : E 0) (u : ∀ i, V i) : Prop where
  initial : u 0 = U b
  layer : ∀ j : Fin m, u j.succ = T j (u j.castSucc)
  terminal : D.Q (Fin.last m) (u (Fin.last m)) = 0
  range : ∀ j : Fin m, D.Q j.castSucc (u j.castSucc) ∈ (D.R j).range

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

theorem background (h : Stable D ρ C) (U : E 0 → V 0)
    (T : ∀ j : Fin m, V j.castSucc → V j.succ)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) (hm : budget C * δ ≤ 1/2)
    (hs : budget C * ‖U 0‖ ≤ r/2) (ht : ∀ j, T j 0 = 0)
    (hu : ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r →
      ‖U b - D.B 0 b - (U c - D.B 0 c)‖ ≤ δ * ‖b-c‖)
    (hl : ∀ j : Fin m, ∀ b, ‖b‖ ≤ r → ∀ c, ‖c‖ ≤ r →
      ‖T j b - D.A j b - (T j c - D.A j c)‖ ≤ ‖ρ‖ * δ * ‖b-c‖) :
    ∃ b u, Background D U T b u ∧
      ‖b‖ ≤ min r (2 * (budget C * ‖U 0‖)) ∧
      ∀ i, ‖u i‖ ≤ ‖ρ‖^i.val * min r (2 * (budget C * ‖U 0‖)) := by
  let A (b : E 0) := U b - D.B 0 b
  let R (j : Fin m) (x : V j.castSucc) := T j x - D.A j x
  let N := weighted ρ A R
  have h0 : ‖N 0‖ ≤ ‖U 0‖ := by
    have he : ∀ j, R j 0 = 0 := by simp [R, ht]
    simpa only [A, map_zero, sub_zero] using origin ρ A he
  have hb := h.budget_nonneg
  have hn (x) (hx : ‖x‖ ≤ r) (y) (hy : ‖y‖ ≤ r) :
      budget C * ‖N x - N y‖ ≤ 1/2 * ‖x-y‖ := by
    have he := lipschitz (U := A) (T := R) h.unit h.small hd hu hl hx hy
    refine (mul_le_mul_of_nonneg_left he hb).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
  have hc := mul_le_mul_of_nonneg_left h0 hb
  obtain ⟨x, hx, hx', he, _⟩ := h.nonlinear N hr (hc.trans hs) hn
  have hs' := le_min hx (hx'.trans (mul_le_mul_of_nonneg_left hc (by norm_num)))
  refine ⟨x.1, scale ρ x.2, ?_, (norm_fst_le _).trans hs', fun i =>
    (scaled ρ x i).trans (mul_le_mul_of_nonneg_left hs' (pow_nonneg (norm_nonneg _) _))⟩
  rw [show scale ρ (N x) = raw A R (x.1, scale ρ x.2) from scale_inv h.unit _] at he
  refine ⟨he.initial.trans ?_, fun j => (he.layer j).trans ?_, he.terminal, he.range⟩
  · simp [raw, A]
  · simp [raw, R]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
