module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Opening
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One refinement of the table of a round vector state. A charge of the
coarse mesh consists of four charges of the fine mesh, so the difference
of the two tables is read from two charges with a short base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Set Real
open Physical (amount first last increment)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H} {κ : ℝ} {m k : ℕ} {J : ℝ → ℝ}

/-- The charge of two equal additions to a base of k slots. -/
def slot (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (m k : ℕ) (κ : ℝ) : ℝ≥0∞ :=
  info ξ M (first m k κ) (last m k κ)

theorem increment_eq (ξ : H) (M : Set ℂ → VonNeumannAlgebra H) (m k : ℕ) (κ : ℝ) :
    increment ξ M m k κ = (slot ξ M m k κ).toReal := rfl

private theorem slot_at (hr : Round ξ M) (hξ : ‖ξ‖ = 1) (hκ : κ ∈ Ioo (1:ℝ) 2) (s : ℝ)
    {a b c e : ℝ} (h₁ : a + Loop.arc m = b) (h₂ : b + k * Loop.arc m = c)
    (h₃ : c + Loop.arc m = e) (h₄ : (b+c)/2 = s + π/2) :
    span ξ M κ a b c e = slot ξ M m k κ := by
  subst h₁ h₂ h₃
  rw [← span_turn hr hξ hκ (-s)]
  unfold span slot first last
  congr 2 <;> linarith only [h₄]

/-- A slot of the coarse mesh is two slots of the fine mesh. -/
theorem slot_refine (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (hm : 0 < m) (hk : k + 2 ≤ 12*m) :
    slot ξ M m k κ = slot ξ M (2*m) (2*k) κ + 2 * slot ξ M (2*m) (2*k+1) κ +
      slot ξ M (2*m) (2*k+2) κ := by
  let h := Loop.arc (2*m)
  have hh : 0 < h := Loop.Lattice.angle_pos (by omega)
  have ha : Loop.arc m = 2*h := by
    dsimp only [h]
    rw [Loop.Lattice.half_angle]
    ring
  have hk₀ : (0:ℝ) ≤ k*h := mul_nonneg (Nat.cast_nonneg _) hh.le
  have ht := Quiet.total hm hk
  rw [ha] at ht
  let b := π/2 - k*h
  let c := π/2 + k*h
  have hbc : b ≤ c := by
    dsimp only [b,c]
    linarith only [hk₀]
  have hs : (c+2*h) - (b-2*h) ≤ π + π/2 := by
    dsimp only [b,c]
    linarith only [ht]
  have h₀ : slot ξ M m k κ = span ξ M κ (b-2*h) b c (c+2*h) := by
    refine (slot_at hr v.unit hκ 0 ?_ ?_ ?_ ?_).symm
    · rw [ha]
      ring
    · rw [ha]
      dsimp only [b,c]
      ring
    · rw [ha]
    · dsimp only [b,c]
      ring
  have h₁ : span ξ M κ (b-h) b c (c+h) = slot ξ M (2*m) (2*k) κ := by
    apply slot_at hr v.unit hκ 0
    all_goals first | rfl | (push_cast; dsimp only [b,c,h]; ring)
  have h₂ : span ξ M κ (b-h) b (c+h) (c+2*h) = slot ξ M (2*m) (2*k+1) κ := by
    apply slot_at hr v.unit hκ (h/2)
    all_goals (push_cast; dsimp only [b,c,h]; ring)
  have h₃ : span ξ M κ (b-2*h) (b-h) c (c+h) = slot ξ M (2*m) (2*k+1) κ := by
    apply slot_at hr v.unit hκ (-(h/2))
    all_goals first | rfl | (push_cast; dsimp only [b,c,h]; ring)
  have h₄ : span ξ M κ (b-2*h) (b-h) (c+h) (c+2*h) = slot ξ M (2*m) (2*k+2) κ := by
    apply slot_at hr v.unit hκ 0
    all_goals (push_cast; dsimp only [b,c,h]; ring)
  rw [h₀, span_left v hM hκ (a' := b-h) (by linarith only [hh]) (by linarith only [hh]) hbc
      (by linarith only [hh]) hs,
    span_right v hM hκ (e' := c+h) (by linarith only [hh]) hbc (by linarith only [hh])
      (by linarith only [hh]) (by linarith only [hs,hh]),
    span_right v hM hκ (e' := c+h) (by linarith only [hh]) (by linarith only [hbc,hh])
      (by linarith only [hh]) (by linarith only [hh]) hs, h₁, h₂, h₃, h₄]
  ring

/-- At a ratio where the fine charges are finite the two tables differ by
the first two fine charges. -/
theorem field_step (v : Vacuum ξ) (hM : Seamless M) (hr : Round ξ M) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (hm : 0 < m) (hf : ∀ k, 0 < k → k + 2 ≤ 12*(2*m) → slot ξ M (2*m) k κ ≠ ⊤) :
    Quiet.field J (increment ξ M) m κ - Quiet.field J (increment ξ M) (2*m) κ =
      16 * m * (2 * increment ξ M (2*m) 1 κ + increment ξ M (2*m) 2 κ) := by
  refine reading_step (K := fun k => increment ξ M m k κ)
    (κ := fun k => increment ξ M (2*m) k κ) (J κ) hm fun k hk hk' => ?_
  have h₁ := hf (2*k) (by omega) (by omega)
  have h₂ := hf (2*k+1) (by omega) (by omega)
  have h₃ := hf (2*k+2) (by omega) (by omega)
  have h₄ : 2 * slot ξ M (2*m) (2*k+1) κ ≠ ⊤ := ENNReal.mul_ne_top (by simp) h₂
  simp only [increment_eq]
  rw [slot_refine v hM hr hκ hm hk', ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h₁,h₄⟩) h₃,
    ENNReal.toReal_add h₁ h₄, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
