module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Geometry and rate of the integral transfer between two consecutive scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Reference
open Recovery.Letter (Word)
open Real (exp)

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V]

/-- The first step shrinks the cutoff, the rest increase it by a small fraction. -/
def Radius (B L' L : ℕ) : Prop :=
  (B = 1 ∧ 4*L' ≤ L ∧ L ≤ 5*L') ∨ (3 ≤ B ∧ L ≤ L' ∧ 20*L' ≤ 21*L)

/-- One integral error estimate for all sufficiently large boxes, with
a fixed local radius coefficient at each of the two levels. -/
def Transfer (p : Letters U) (F : ∀ s, Word U s → ℝ) (q : Letters V) (G : ∀ s, Word V s → ℝ)
    (B M' M C₀ L₀ : ℕ) (K c : ℝ) : Prop :=
  ∀ L L' R : ℕ, L₀ ≤ L → Radius B L' L → C₀*L^4 ≤ R →
    ∀ η : ℝ, Large p F L' M' (2*B*R) η →
      Large q G L M R (2*η + K*(1+(R:ℝ))^9*exp (-(c*L)))

namespace Radius

variable {B L' L C₀ R D : ℕ}

theorem first (hL : 16 ≤ L) : Radius 1 (L/4) L :=
  Or.inl ⟨rfl,by omega,by omega⟩

theorem later (hb : 3 ≤ B) (hd : 20*D ≤ L) : Radius B (L+D) L :=
  Or.inr ⟨hb,by omega,by omega⟩

theorem length (h : Radius B L' L) : L ≤ 5*L' ∧ 20*L' ≤ 21*L := by
  rcases h with h|h <;> omega

theorem positive (h : Radius B L' L) : 1 ≤ B := by
  rcases h with h|h <;> omega

theorem fourth (h : Radius B L' L) : L'^4 ≤ 2*L^4 := by
  have he := Nat.pow_le_pow_left h.length.2 4
  rw [mul_pow,mul_pow] at he
  norm_num at he
  omega

theorem fits (h : Radius B L' L) (hr : C₀*L^4 ≤ R) : C₀*L'^4 ≤ 2*B*R := by
  calc
    _ ≤ C₀*(2*L^4) := Nat.mul_le_mul_left _ h.fourth
    _ = 2*(C₀*L^4) := mul_left_comm _ _ _
    _ ≤ 2*B*R := Nat.mul_le_mul (by have := h.positive; omega) hr

end Radius

variable {p : Letters U} {F : ∀ s, Word U s → ℝ} {q : Letters V} {G : ∀ s, Word V s → ℝ}
    {B M' M C₀ L₀ C₁ L₁ : ℕ} {K K' c c' : ℝ}

theorem Transfer.relax (h : Transfer p F q G B M' M C₀ L₀ K c)
    (hC : C₀ ≤ C₁) (hL : L₀ ≤ L₁) (hK : K ≤ K') (hK' : 0 ≤ K') (hc : c' ≤ c) :
    Transfer p F q G B M' M C₁ L₁ K' c' := by
  intro L L' R ht hr hw η he
  have hw' := (Nat.mul_le_mul_right (L^4) hC).trans hw
  apply Strong.mono (h L L' R (hL.trans ht) hr hw' η he)
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg L))))
      (Real.exp_pos _).le (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
