module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Finite

/-! With the volume fixed first, one upward derivative costs at most the weak level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Ladder Finset Filter Endpoint


open Report (Record)
open Schatten (norm raise)

def Many (R J m : ℕ) (v l δ : ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ FiniteBound J C ∧ ∀ I I' : Mark R,
    Slice.total R J v * (2 * √(l/(m:ℝ)) * C) ≤ width δ I * width δ I'

theorem eventually_many (R J : ℕ) (v l δ : ℝ) : ∀ᶠ m : ℕ in atTop, Many R J m v l δ := by
  obtain ⟨C,hC,h⟩ := pair_uniform J
  have h₁ : ∀ᶠ m : ℕ in atTop, ∀ I I' : Mark R,
      Slice.total R J v * (2 * √(l/(m:ℝ)) * C) ≤ width δ I * width δ I' := by
    rw [eventually_all]
    intro I
    rw [eventually_all]
    intro I'
    have h₂ := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul l).sqrt
    simp only [mul_one_div,mul_zero,Real.sqrt_zero] at h₂
    have h₃ := (((h₂.const_mul 2).mul_const C).const_mul (Slice.total R J v))
    simp only [mul_zero,zero_mul] at h₃
    exact h₃.eventually_le_const (mul_pos (width_pos _ _) (width_pos _ _))
  exact h₁.mono fun _ hm => ⟨C,hC,h,hm⟩


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s w : ℝ} {K J R : ℕ}

namespace Board

variable (P : Board μ s w R K J)

/-- The rising part of one observation, before imposing the support test for climbing. -/
def rise (k : Fin K) (ξ : Record K) (g : ℝ) : Walk.Entry ↥(slab s w R) → Walk.Entry ↥(slab s w R) → ℝ :=
  fun a b => P.T.riseGain k ξ g * P.G k ξ (Walk.prepend (P.site k) a) b

variable {P : Board μ s w R K J} {S : Low.Stop P.T} {l δ : ℝ}

theorem rise_small (h : Many R J P.m P.Λ.v l δ) (hR : P.Λ.T = R)
    (hQ : ∀ x ω, |P.Q x ω| ≤ 1) (hw : ∀ k : Fin K, ∀ ξ, k.val < S.time ξ →
      P.T.wide k.val ξ (fun _ => 1) ≤ 2)
    (k : Fin K) (ξ : Record K) (hk : k.val < S.time ξ) {g : ℝ} (hg : 0 ≤ g)
    (hg' : g^2 ≤ l/P.m) (I I' : Mark R) :
    norm 4 (raise Report.final (P.coeff I) (P.coeff I') Report.table k (P.rise k ξ g)) ≤
      width δ I * width δ I' := by
  obtain ⟨C,hC,h₁,h₂⟩ := h
  have h₃ := S.mass_ne hk.le
  have h₄ := P.T.riseGain_le (S.small ξ k hk) hg
  have h₅ : |P.T.riseGain k ξ g| ≤ 2 * √(l/P.m) := by
    rw [abs_of_nonneg h₄.1]
    exact h₄.2.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hg') zero_le_two)
  have h₆ (U : Mark R) : ∑ a, P.coeff U a ^ 2 ≤ Slice.total R J P.Λ.v := by
    unfold coeff
    rw [hR]
    exact (labelWeight_sq_le _ _ P.Λ.v_pos _).trans (Slice.total_le _ _ _ _ P.Λ.v_pos)
  refine (Schatten.norm_four_le_two _).trans ((Schatten.raise_norm_le _
    (h₆ I) (h₆ I') (by positivity) ?_).trans (h₂ I I'))
  intro a b _ _
  rw [rise,abs_mul]
  exact mul_le_mul h₅ (h₁ P.T k ξ P.tame hQ h₃ (hw k ξ hk) _ _
    (Nat.succ_le_succ (Nat.le_of_lt_succ a.1.isLt)) (Nat.le_of_lt_succ b.1.isLt))
    (abs_nonneg _) (by positivity)

end Board

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
