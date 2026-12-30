module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Robust
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control arbitrary observations by the finite return equations, then use symmetry to obtain an operator bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℝ}

omit [NormedSpace ℝ E] in
theorem Decay.add {f g : ℕ → E} (hf : Decay q f) (hg : Decay q g) :
    Decay q fun n => f n + g n := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  exact ⟨C+D,add_nonneg hC hD,fun n => (norm_add_le _ _).trans
    ((add_le_add (hf n) (hg n)).trans_eq (add_mul C D _).symm)⟩

/-- Summable after division by the desired power of the radius. -/
def Controlled (q : ℝ) (H : ℕ → X →L[ℝ] E) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ n, cost q H n ≤ B

theorem Controlled.past_decay {H : ℕ → X →L[ℝ] E} {w : ℕ → X}
    (h : Controlled q H) (hq : 0 < q) (hw : Decay q w) : Decay q (past H w) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨B*C,mul_nonneg hB hC,fun n => ?_⟩
  rw [mul_assoc]
  exact (past_bound hq (fun i _ => hw i)).trans
    (mul_le_mul_of_nonneg_right (h n) (by positivity))

namespace Feedback

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On the dense set of tests only coefficients of the marked propagation
are needed. Bounds on the endpoints may depend on the individual test. -/
def Tested (a : Feedback H X) (q : ℝ) (s : Set H) : Prop :=
  ∀ x ∈ s, Decay q (a.initial x) ∧ (Decay q fun n => ⟪x,(a.S^n) x⟫_ℝ) ∧
    Controlled q (a.edge (innerSL ℝ x))

theorem transfer (a : Feedback E X) (hq : 0 < q) (ha : ‖a.full‖ < q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H],
      ∀ b : Feedback H X,
      (∀ n, cost q (b.kernel-a.kernel) n ≤ δ) → Symmetric b.full →
      ∀ s, Dense s → b.Tested q s → ‖b.full‖ ≤ q := by
  obtain ⟨δ,hδ,hw⟩ := a.robust hq ha
  refine ⟨δ,hδ,?_⟩
  intro H _ _ b hk hs s hd ht
  refine hs.norm_le hq hd fun x hx => ?_
  obtain ⟨hi,hx',he⟩ := ht x hx
  have hsignal := hw _ hk _ _ hi (b.renewal x)
  have h := hx'.add (he.past_decay hq hsignal)
  have heq (n) : ⟪x,(b.full^n) x⟫_ℝ = ⟪x,(b.S^n) x⟫_ℝ + past (b.edge (innerSL ℝ x))
      (b.signal x) n := b.observation (innerSL ℝ x) x n
  simp only [heq]
  exact h

end Feedback

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
