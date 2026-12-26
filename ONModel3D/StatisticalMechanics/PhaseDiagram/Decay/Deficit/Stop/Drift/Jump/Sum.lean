module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Price

/-! Collecting the charges of the eight products in the exact step. The resulting
price uses one scalar for each marked side. See onset/jump.md (3)–(5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Matrix Finset Schatten Endpoint Ladder
open Report (Record)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk (Entry)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert (Scale Pick Old)
open scoped Classical

namespace Jump

/-- A common scale for the marked products at a single observation. -/
def cost (D : ℝ) (r : ℕ) (P ρ C z x y : ℝ) : ℝ :=
  (4*(4+D) * (r:ℝ)^3 * P * ρ) * (((1+C)*z + x) * y)

variable {D E P ρ C z x y : ℝ} {r : ℕ}

theorem cost_nonneg (hD : 0 ≤ D) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ cost D r P ρ C z x y := by
  unfold cost
  positivity

theorem costs (hD : 0 ≤ D) (hr : 4 ≤ r) (hP : 1 ≤ P) (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    4 * ((2 * (ρ*z)) * (2*y)) ≤ cost D r P ρ C z x y ∧
    2 * (4 * ((ρ*z) * y)) ≤ cost D r P ρ C z x y ∧
    4 * (((r:ℝ)^3 * (ρ * (3*C*z + 3*x))) * y) ≤ cost D r P ρ C z x y ∧
    ∀ E, 0 ≤ E → E ≤ D →
      4 * ((ρ*z) * (E * P * (C*y))) ≤ cost D r P ρ C z x y := by
  let f := (1+C)*z+x
  have hf : 0 ≤ f := by unfold f; positivity
  have h₁ : 1 ≤ (r:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have h₂ : z ≤ f := by unfold f; nlinarith
  have h₃ : C*z+x ≤ f := by unfold f; linarith
  have h₄ : C*z ≤ f := (le_add_of_nonneg_right hx).trans h₃
  have h₅ : 16 * ρ * (z*y) ≤ cost D r P ρ C z x y := by
    calc _ = 16 * 1 * 1 * ρ * (z*y) := by ring
      _ ≤ 4*(4+D) * (r:ℝ)^3 * P * ρ * (f*y) := by gcongr; linarith
  refine ⟨le_trans (le_of_eq (by ring)) h₅,le_trans ?_ h₅,?_,fun E hE hED => ?_⟩
  · nlinarith [mul_nonneg hρ (mul_nonneg hz hy)]
  · calc
      _ = 12 * (r:ℝ)^3 * 1 * ρ * ((C*z+x)*y) := by ring
      _ ≤ 4*(4+D) * (r:ℝ)^3 * P * ρ * (f*y) := by gcongr; linarith
  · calc
      _ = 4*E * 1 * P * ρ * ((C*z)*y) := by ring
      _ ≤ 4*(4+D) * (r:ℝ)^3 * P * ρ * (f*y) := by gcongr; linarith

variable {n X : Type} [Fintype n] {e : n → ℕ} {w w' : n → ℝ} {p : n → X} {k : ℕ}
  {G H : X → X → ℝ} {F : ℕ → X → X → ℝ} {u : ℝ}

theorem combine {b : ℝ} (hb : |b| ≤ 1/2)
    (hH : Row.Jump (raise e w w' p k H) (u^2))
    (hG : Row.Jump ((1+b) • raise e w w' p k G) (u^2))
    (hF : ∀ d : ℕ, ∀ [NeZero d], d ≤ 3 →
      Row.Jump (raise e w w' p k (F d)) (u^2) ∧
      Row.Jump (raise e w w' p k (fun a b => F d b a)) (u^2)) :
    let R := fun a b => F 1 a b + F 2 a b + F 3 a b
    Row.Jump (raise e w w' p k fun x y =>
      (1 - b^2)⁻¹ * ((H x y - (1+b) * G x y) - (R x y + R y x))) ((32*u)^2) := by
  have ht : |(1 - b^2)⁻¹| ≤ 2 := by
    have h : 3/4 ≤ 1-b^2 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith)),inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  dsimp only
  rw [raise_smul,raise_sub,raise_sub,raise_smul]
  simp only [raise_add]
  intro J _ Y
  refine Row.Jump.mono (Row.Jump.scale_sq (Row.Jump.mono (Row.Jump.sub (hH.sub hG)
    (Row.Jump.add (Row.Jump.three (hF 1 (by decide)).1 (hF 2 (by decide)).1 (hF 3 (by decide)).1)
      (Row.Jump.three (hF 1 (by decide)).2 (hF 2 (by decide)).2 (hF 3 (by decide)).2)))
      (show _ ≤ (16*u)^2 by nlinarith [sq_nonneg u])) ht) ?_ Y
  exact le_of_eq (by ring)

end Jump

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
