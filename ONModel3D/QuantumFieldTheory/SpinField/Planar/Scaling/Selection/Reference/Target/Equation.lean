module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Trajectory
import Mathlib.Tactic.Abel

/-! The same nonlinear transfer transports the source and its target.
We use the derivative bound at both backgrounds, and a separate constant
for the higher derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Tuning

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E → F} {D : E → E →L[ℝ] F}
    {r C K L M u ρ ε : ℝ} {j m : ℕ}

theorem increase (h : Regular T D r C) (hk : C ≤ K) : Regular T D r K := by
  obtain ⟨A,ha,hl⟩ := h.second
  exact ⟨h.radius,h.nonneg.trans hk,h.first,A,fun x hx => ⟨(ha x hx).1,(ha x hx).2.trans hk⟩,
    fun x hx y hy => (hl x hx y hy).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))⟩

theorem variation (h : Regular T D r C) {B : E} (hb : ‖B‖ ≤ r) (hl : ‖D B‖ ≤ L) (v y : E) :
    ‖D B v - D 0 y‖ ≤ L * ‖v-y‖ + C * ‖B‖ * ‖y‖ := by
  have hd := h.derivative (hb.trans (le_add_of_nonneg_right h.radius))
    (Z := 0) (by simpa using add_nonneg h.radius h.radius)
  rw [sub_zero] at hd
  rw [show D B v - D 0 y = D B (v-y) + (D B-D 0) y by rw [map_sub, sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    (((D B).le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
    (((D B-D 0).le_opNorm _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {s : ∀ i, State (V i)} {g : ∀ i, V i →L[ℝ] V i}

def Evolution (s : ∀ i, State (V i)) (g : ∀ i, V i →L[ℝ] V i) (m : ℕ) (r C L : ℝ) : Prop :=
  ∀ i < m, ∃ (T : V i → V (i+1)) (D : V i → V i →L[ℝ] V (i+1)),
    Transfer (s i).B (g i) (g (i+1)) T D r C L ∧ ‖D 0‖ ≤ L ∧ s (i+1) = (s i).next T D

namespace Evolution

variable (h : Evolution s g m r C L)
include h

theorem target (b : Bounds r C L M u ρ ε)
    (h0 : ‖(s 0).Y-(s 0).y‖ ≤ M * size ε u m 0 ^ 2)
    (hy : ∀ i ≤ m, ‖(s i).y‖ ≤ (C-1) * size ε u m i) (hj : j ≤ m) :
    ‖(s j).Y‖ ≤ C * size ε u m j ∧ ‖(s j).Y-(s j).y‖ ≤ M * size ε u m j ^ 2 := by
  refine quadratic (Y := fun i => (s i).Y) (y := fun i => (s i).y) b h0 hy ?_ hj
  intro i hi
  obtain ⟨T,D,ht,hl,he⟩ := h i hi
  exact ⟨T,D,ht.regular,ht.normalized,hl,congrArg State.Y he,congrArg State.y he⟩

theorem tangent (hj : j < m) (hb : ‖(s j).B‖ ≤ r) :
    ‖(s (j+1)).v - (s (j+1)).y‖ ≤ L * ‖(s j).v - (s j).y‖ +
      C * ‖(s j).B‖ * ‖(s j).y‖ := by
  obtain ⟨T,D,ht,_,he⟩ := h j hj
  rw [he]
  exact variation ht.regular hb ht.linear _ _

theorem transfer (hk : C ≤ K) (hj : j < m) :
    ∃ (T : V j → V (j+1)) (D : V j → V j →L[ℝ] V (j+1)),
      Transfer (s j).B (g j) (g (j+1)) T D r K L ∧ s (j+1) = (s j).next T D := by
  obtain ⟨T,D,ht,_,he⟩ := h j hj
  exact ⟨T,D,⟨increase ht.regular hk,ht.normalized,ht.linear,ht.base,ht.zero⟩,he⟩

end Evolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
