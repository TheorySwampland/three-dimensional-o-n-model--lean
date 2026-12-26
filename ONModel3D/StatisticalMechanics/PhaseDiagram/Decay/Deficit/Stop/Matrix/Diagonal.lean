module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Increase

/-! Improvement of the entire diagonal threshold, with the unmarked initial part removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Report Ladder Endpoint Finset Matrix


open Schatten (norm frozen cut lift Below Kernel raise held live halted Rough)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}

theorem sqrt_moment (T : Schatten.Tree (Record K)) {p : ℝ} (hp : 0 < p)
    (X : Record K → ℝ) (hx : ∀ ξ, 0 ≤ X ξ) :
    T.moment p (fun ξ => √(X ξ)) = √(T.moment (p/2) X) := by
  have h := T.moment_pow (half_pos hp) zero_lt_two (fun ξ => √(X ξ))
  simp only [abs_of_nonneg (Real.sqrt_nonneg _),Real.rpow_two,Real.sq_sqrt (hx _),
    mul_div_cancel₀ p two_ne_zero] at h
  rw [h,Real.sqrt_sq (T.moment_nonneg _ _)]

theorem diagonal_bound {A p : ℝ} (hA : Allowance A) (hp : Fitted p) (hp' : 2 ≤ p) :
    ∃ Z > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}
    {P : Board μ s w R K J} {S : Low.Stop P.T} {act : ℕ → Record K → Prop}
    {δ B ζ e C₀ r d : ℝ},
    AtStop (P := P) S act → 1 ≤ B → 0 ≤ r → 0 ≤ e → P.Start δ d → 0 ≤ d →
    DriftBound S P.Q P.site P.m J P.Λ act p δ B e ζ C₀ → ∀ I : Mark R,
      S.chance.tree.moment (p/2) (fun ξ => P.stack I I (S.time ξ) ξ) ≤ r * (B * I.size^δ)^2 →
      S.chance.tree.moment p (fun ξ => P.charge (√A*2) I (S.time ξ) ξ) ≤
        √A * (d+√(Z*(r+e))) * B * I.size^δ := by
  obtain ⟨Z,hZ,h⟩ := increase_bound hp hp'
  refine ⟨Z,hZ,fun {Ω} _ {μ s w K J R P S act δ B ζ e C₀ r d} hs hB hr he hw hd hf I hi => ?_⟩
  obtain ⟨M,hM,h₁,h₂⟩ := h hs hr he hf I hi
  let T := S.chance.tree
  have hp₁ := one_le_two.trans hp'
  have hp₀ := zero_lt_one.trans_le hp₁
  have hu := Real.rpow_pos_of_pos I.size_pos δ
  have h₃ := moment_le (T := T) hp₀.le (X := fun ξ => P.charge (√A*2) I (S.time ξ) ξ)
    (fun _ => le_max_left _ _) fun ξ => hA.excess hs hw hd I ξ (M ξ) (hM ξ) (h₁ ξ)
  rw [T.moment_smul hp₀,abs_of_nonneg (Real.sqrt_nonneg _)] at h₃
  have h₄ := T.moment_add_le hp₁ (fun _ => d*I.size^δ) fun ξ => √(norm 4 (M ξ))
  rw [T.moment_const hp₀,abs_of_nonneg (mul_nonneg hd hu.le),
    sqrt_moment T hp₀ (fun ξ => norm 4 (M ξ)) (fun _ => Schatten.norm_nonneg _ _)] at h₄
  have h₅ := Real.sqrt_le_sqrt h₂
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at h₅
  have h₆ := mul_le_mul_of_nonneg_right hB (mul_nonneg hd hu.le)
  exact h₃.trans ((mul_le_mul_of_nonneg_left (h₄.trans (add_le_add (by simpa only [one_mul] using h₆)
    h₅)) (Real.sqrt_nonneg _)).trans_eq (by ring))

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
