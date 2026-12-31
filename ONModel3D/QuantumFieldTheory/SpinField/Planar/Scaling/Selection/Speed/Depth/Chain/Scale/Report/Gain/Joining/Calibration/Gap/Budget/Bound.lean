module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fold

/-! Keep the total edit bounded as an operator, uniformly in the real
perturbation. This finite bound can depend on the entire parent width.
It does not enter the high spectral rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget

open Finset
open Recovery.Letter (Word)
open scoped Classical

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r : ℕ} {Ω : Type*} {Z : Tests Ω A E m} {B ρ K L : ℝ} {a b c : ℕ}

def Bounded (Z : Tests Ω A E m) (r : ℕ) (ρ B : ℝ) (a c : ℕ) (K : ℝ) :=
  ∃ p : Pass A E m r, (∀ ω, p.Exact (Z.row ω) (Z.read ω a) (Z.read ω c)) ∧
    (∀ x, ρ^c * ‖p.advance x‖ ≤ K * (ρ^a * ‖x‖)) ∧
    ∀ w x, ‖p.edit w x‖ + ‖p.advance x‖ ≤ B^(c-a) * ‖x‖

namespace Bounded

theorem forget (h : Bounded Z r ρ B a c K) :
    Available Z r (fun j => ρ^j) a c K := by
  obtain ⟨p,hp,he,_⟩ := h
  exact ⟨p,hp,he⟩

theorem mono (h : Bounded Z r ρ B a c K) (hρ : 1 ≤ ρ) (hs : K ≤ L) :
    Bounded Z r ρ B a c L := by
  obtain ⟨p,hp,he,hb⟩ := h
  exact ⟨p,hp,fun x => (he x).trans (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (pow_nonneg (zero_le_one.trans hρ) _) (norm_nonneg x))),hb⟩

theorem follow (h : Bounded Z r ρ B a b K) (h' : Bounded Z r ρ B b c L)
    (hB : 1 ≤ B) (hab : a ≤ b) (hbc : b ≤ c) (hl : 0 ≤ L) :
    Bounded Z r ρ B a c (K*L) := by
  obtain ⟨p,hp,he,h₁⟩ := h
  obtain ⟨q,hq,hf,h₂⟩ := h'
  refine ⟨p.follow q,fun ω => (hp ω).follow (hq ω),fun x => ?_,fun w x => ?_⟩
  · rw [mul_comm K L,mul_assoc]
    exact (hf _).trans (mul_le_mul_of_nonneg_left (he x) hl)
  simp only [Pass.follow,_root_.add_apply,ContinuousLinearMap.comp_apply]
  have ht := add_le_add (le_mul_of_one_le_left (norm_nonneg (p.edit w x))
    (one_le_pow₀ hB (n := c-b))) (h₂ w (p.advance x))
  rw [← mul_add] at ht
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [add_assoc]
  exact ht.trans ((mul_le_mul_of_nonneg_left (h₁ w x) (pow_nonneg (zero_le_one.trans hB) _)).trans_eq
    (by rw [← mul_assoc,← pow_add,show c-b+(b-a) = c-a by omega]))

theorem create (hρ : 1 ≤ ρ) (hB : 1 ≤ B) (hac : a < c) (hL : L + K ≤ B)
    (p : Pass A E m r) (hp : ∀ ω, p.Exact (Z.row ω) (Z.read ω a) (Z.read ω c))
    (he : ∀ x, ρ^c * ‖p.advance x‖ ≤ K * (ρ^a * ‖x‖))
    (hb : ∀ w x, ‖p.edit w x‖ ≤ L * ‖x‖) : Bounded Z r ρ B a c K := by
  refine ⟨p,hp,he,fun w x => ?_⟩
  have hx : ‖p.advance x‖ ≤ K * ‖x‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos (one_pos.trans_le hρ) a)
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ hac.le) (norm_nonneg _)).trans (he x)
  refine (add_le_add (hb w x) hx).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hL.trans (le_self_pow₀ hB (by omega))) (norm_nonneg _)

end Bounded
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Budget
end
