module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import Mathlib.Tactic.Positivity

/-! Preparation of a vector by operators in the commutant. A single
estimate on one disk also applies to every smaller disk. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Real
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The error coefficient and the logarithmic cost are kept separate. -/
def Prepares (M : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ Y ∈ M.commutant, ‖Y‖ ≤ exp k ∧ ‖x - Y Ω‖ ≤ A * (1 + log k)/k

/-- A preparation estimate on each disk for the source vectors. -/
def Prepared (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ Y ∈ (planeNet G.net (Metric.ball 0 R)).commutant, ‖Y‖ ≤ exp (C*k) ∧
      ‖ξ T - Y G.vacuum‖ ≤ C * (1 + log k)/k

variable {M N : VonNeumannAlgebra H} {Ω x : H} {A B : ℝ}

theorem Prepares.mono (h : Prepares M Ω x A) (hN : N ≤ M) (hAB : A ≤ B) :
    Prepares N Ω x B := by
  intro k hk
  obtain ⟨Y,hY,hn,he⟩ := h k hk
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  refine ⟨Y,VonNeumannAlgebra.mem_commutant_iff.mpr fun Z hZ =>
    VonNeumannAlgebra.mem_commutant_iff.mp hY Z (hN hZ),hn,he.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAB
    (add_nonneg zero_le_one (log_nonneg h₁))) k.cast_nonneg

theorem prepared_of_large_disk {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ} {Δ : ℝ}
    (h : ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 0 < R → ∃ r A : ℝ, R ≤ r ∧
      Prepares (planeNet G.net (Metric.ball 0 r)) G.vacuum (ξ T) A) : Prepared G ξ F Δ := by
  intro T hT R hR
  obtain ⟨r,A,hr,h⟩ := h T hT R hR
  let C := max 1 A
  have hC : 1 ≤ C := le_max_left _ _
  have h' := h.mono (planeNet_monotone G.net (Metric.ball_subset_ball hr)) (le_max_right 1 A)
  refine ⟨C,zero_lt_one.trans_le hC,fun k hk => ?_⟩
  obtain ⟨Y,hY,hn,he⟩ := h' k hk
  exact ⟨Y,hY,hn.trans (exp_le_exp.mpr (le_mul_of_one_le_left k.cast_nonneg hC)),he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
