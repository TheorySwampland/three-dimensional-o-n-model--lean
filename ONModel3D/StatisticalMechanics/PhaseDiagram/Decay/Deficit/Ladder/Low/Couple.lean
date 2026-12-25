module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Tree.Moment
import Mathlib.Tactic.Linarith

/-! Two coupled linear inequalities between the moments of the low orders.
positive/single.md, the section on the second and the third order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Schatten

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω}

/-- Minkowski's inequality with four terms and a constant. -/
theorem moment_four {p : ℝ} (hp : 1 ≤ p) {X Y Z W U : Ω → ℝ} {a b c d e : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hX : ∀ ω, 0 ≤ X ω)
    (h : ∀ ω, X ω ≤ a * Y ω + b * Z ω + c * W ω + d * U ω + e) :
    T.moment p X ≤ a * T.moment p Y + b * T.moment p Z + c * T.moment p W + d * T.moment p U + e := by
  have hp0 : 0 < p := by linarith
  have h1 : T.moment p X ≤ T.moment p fun ω => a * Y ω + b * Z ω + c * W ω + d * U ω + e :=
    Schatten.Tree.moment_mono hp0.le fun ω => by
      rw [abs_of_nonneg (hX ω)]; exact (h ω).trans (le_abs_self _)
  have h2 := T.moment_add_le hp (fun ω => a * Y ω + b * Z ω + c * W ω + d * U ω) fun _ => e
  have h3 := T.moment_add_le hp (fun ω => a * Y ω + b * Z ω + c * W ω) fun ω => d * U ω
  have h4 := T.moment_add_le hp (fun ω => a * Y ω + b * Z ω) fun ω => c * W ω
  have h5 := T.moment_add_le hp (fun ω => a * Y ω) fun ω => b * Z ω
  rw [T.moment_const hp0, abs_of_nonneg he] at h2
  rw [T.moment_smul hp0, abs_of_nonneg hd] at h3
  rw [T.moment_smul hp0, abs_of_nonneg hc] at h4
  rw [T.moment_smul hp0, T.moment_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb] at h5
  linarith

/-- The two coupled inequalities of the low orders. -/
theorem coupled {L a d G₂ G₃ A κ₂ κ₃ a₁ a₂ ε₁ ε₃ : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hG₃ : 0 ≤ G₃) (hA : 0 ≤ A) (h₂ : 0 ≤ κ₂) (h₃ : 0 ≤ κ₃) (h₁ : 0 ≤ a₁) (h₂' : 0 ≤ a₂)
    (hε₁ : 0 ≤ ε₁) (hε₃ : 0 ≤ ε₃) (hε : ε₁ ≤ 1) (hs : 32 * a * L^2 * (ε₁ + ε₃) ≤ 1)
    (H₂ : G₂ ≤ 4 * a * (L * (G₃ + κ₃) + a₂) + 2 * ε₁ * (L * κ₂ + a₁))
    (H₃ : G₃ ≤ 2 * d * A + 2 * ((L * (G₂ + κ₂) + a₁) * (ε₃ + 2 * ε₁^2) +
      2 * ε₁ * (L * κ₃ + a₂))) :
    let e := ε₁ + ε₃
    let S := κ₂ + κ₃ + a₁ + a₂
    let C := 4 * d + 2 * (4 * L * (4 * a + 2) * (1 + L) + 8 * (1 + L))
    G₃ ≤ C * (A + e * S) ∧ G₂ ≤ (4 * a * L * C + 4 * a * (1 + L) + 2 * (1 + L)) *
      (A + κ₃ + a₂ + e * S) := by
  intro e S C
  have he : 0 ≤ e := add_nonneg hε₁ hε₃
  have hS : 0 ≤ S := by positivity
  have hC : 0 ≤ C := by positivity
  have u₁ : L * κ₂ + a₁ ≤ (1 + L) * S := by
    have := mul_nonneg hL h₃; have := mul_nonneg hL h₁; have := mul_nonneg hL h₂'
    simp only [S]; nlinarith
  have u₂ : L * κ₃ + a₂ ≤ (1 + L) * S := by
    have := mul_nonneg hL h₂; have := mul_nonneg hL h₁; have := mul_nonneg hL h₂'
    simp only [S]; nlinarith
  have u₃ : ε₃ + 2 * ε₁^2 ≤ 2 * e := by simp only [e]; nlinarith
  have v₁ : 0 ≤ (1 + L) * S := by positivity
  have w₁ : 0 ≤ L * κ₂ + a₁ := by positivity
  have w₂ : 0 ≤ L * κ₃ + a₂ := by positivity
  have x₁ : G₂ ≤ 4 * a * L * G₃ + (4 * a + 2) * ((1 + L) * S) := by
    have t₁ : 4 * a * (L * κ₃ + a₂) ≤ 4 * a * ((1 + L) * S) :=
      mul_le_mul_of_nonneg_left u₂ (by positivity)
    have t₂ : 2 * ε₁ * (L * κ₂ + a₁) ≤ 2 * 1 * ((1 + L) * S) :=
      mul_le_mul (by linarith) u₁ w₁ (by norm_num)
    linarith
  have x₂ : L * G₂ ≤ L * (4 * a * L * G₃ + (4 * a + 2) * ((1 + L) * S)) :=
    mul_le_mul_of_nonneg_left x₁ hL
  have x₃ : (L * (G₂ + κ₂) + a₁) * (ε₃ + 2 * ε₁^2) ≤
      (L * (4 * a * L * G₃ + (4 * a + 2) * ((1 + L) * S)) + (1 + L) * S) * (2 * e) := by
    have t₀ : 0 ≤ L * (4 * a * L * G₃ + (4 * a + 2) * ((1 + L) * S)) + (1 + L) * S := by positivity
    have t₁ : L * (G₂ + κ₂) + a₁ ≤ L * (4 * a * L * G₃ + (4 * a + 2) * ((1 + L) * S)) +
        (1 + L) * S := by linarith
    exact mul_le_mul t₁ u₃ (by positivity) t₀
  have x₄ : 2 * ε₁ * (L * κ₃ + a₂) ≤ 2 * e * ((1 + L) * S) :=
    mul_le_mul (by simp only [e]; linarith) u₂ w₂ (by positivity)
  have x₅ : 16 * a * L^2 * e * G₃ ≤ 1/2 * G₃ :=
    mul_le_mul_of_nonneg_right (by simp only [e]; linarith) hG₃
  have y₃ : G₃ ≤ C * (A + e * S) := by
    have t₁ : G₃ ≤ 4 * d * A + 2 * (4 * L * (4 * a + 2) * (1 + L) + 8 * (1 + L)) * (e * S) := by
      linarith
    have t₂ : 4 * d * A ≤ C * A := mul_le_mul_of_nonneg_right (by
      simp only [C]; linarith [show 0 ≤ 2 * (4 * L * (4 * a + 2) * (1 + L) + 8 * (1 + L)) by
        positivity]) hA
    have t₃ : 2 * (4 * L * (4 * a + 2) * (1 + L) + 8 * (1 + L)) * (e * S) ≤ C * (e * S) :=
      mul_le_mul_of_nonneg_right (by simp only [C]; linarith) (mul_nonneg he hS)
    linarith
  refine ⟨y₃, ?_⟩
  have z₁ : 4 * a * L * G₃ ≤ 4 * a * L * C * (A + e * S) := by
    have := mul_le_mul_of_nonneg_left y₃ (show 0 ≤ 4 * a * L by positivity)
    linarith
  have z₂ : 4 * a * (L * κ₃ + a₂) ≤ 4 * a * (1 + L) * (κ₃ + a₂) := by
    have t₁ : L * κ₃ + a₂ ≤ (1 + L) * (κ₃ + a₂) := by nlinarith [mul_nonneg hL h₂']
    have := mul_le_mul_of_nonneg_left t₁ (show 0 ≤ 4 * a by positivity)
    linarith
  have z₃ : 2 * ε₁ * (L * κ₂ + a₁) ≤ 2 * (1 + L) * (e * S) := by
    have := mul_le_mul (show 2 * ε₁ ≤ 2 * e by simp only [e]; linarith) u₁ w₁ (by positivity)
    linarith
  have z₄ : 0 ≤ 4 * a * L * C := by positivity
  have z₅ : 0 ≤ 4 * a * (1 + L) := by positivity
  have z₆ : 0 ≤ 2 * (1 + L) := by positivity
  have z₇ := mul_nonneg he hS
  have q₁ := mul_le_mul_of_nonneg_left (show A + e * S ≤ A + κ₃ + a₂ + e * S by linarith) z₄
  have q₂ := mul_le_mul_of_nonneg_left (show κ₃ + a₂ ≤ A + κ₃ + a₂ + e * S by linarith) z₅
  have q₃ := mul_le_mul_of_nonneg_left (show e * S ≤ A + κ₃ + a₂ + e * S by linarith) z₆
  rw [add_mul, add_mul]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
