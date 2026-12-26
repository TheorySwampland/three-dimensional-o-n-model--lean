module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Flow.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Rest

/-! The same observed family after replacing the initial values. The gaps from time zero
and the quadratic costs of the changes are unaffected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {V : Type} {K m N : ℕ} {Z₂ : V → V → ℝ} {Z₃ : V → V → V → ℝ}
  {F : Flow V K} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {γ : Fin K → ℝ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ}

variable [Fintype V] [DecidableEq V] {Ω : Type} [Fintype Ω]
  {T : Schatten.Tree Ω} {ε : ℕ → Ω → ℝ} {c : Fin K → Ω → ℝ}
  {G : Ω → Flow V K} {g : Ω → Fin K → ℝ}
  {d₁ : Ω → Fin K → V → ℝ} {d₂ : Ω → Fin K → V → V → ℝ}

theorem Family.rebase (h : Family T ε G c step start g d₁ d₂ l N)
    (h₂ : ∀ x y, Z₂ x y = Z₂ y x)
    (h₃ : ∀ x y z, Z₃ x y z = Z₃ y x z) (h₄ : ∀ x y z, Z₃ x y z = Z₃ x z y) :
    Family T ε (fun ω => (G ω).rebase Z₂ Z₃) c step start g
      (fun ω => shiftOne (G ω) Z₂ step (g ω) (d₁ ω))
      (fun ω => shiftTwo (G ω) Z₃ step (g ω) (d₂ ω)) l N where
  observed ω := (h.observed ω).rebase _ _
  symmetric ω := (h.symmetric ω).rebase h₂ h₃ h₄
  drift ω k x y := by
    rw [shiftTwo,shiftTwo,h.drift ω k x y,(h.symmetric ω).last _ _ x y,h₄ _ x y]
  strength := h.strength
  known := h.known

namespace Flow

variable (F Z₂ Z₃)

omit [DecidableEq V] in
@[simp] theorem rebase_moveTwo : moveTwo (F.rebase Z₂ Z₃) = moveTwo F := by
  simp only [moveTwo,rebase,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

omit [DecidableEq V] in
@[simp] theorem rebase_moveThree : moveThree (F.rebase Z₂ Z₃) = moveThree F := by
  simp only [moveThree,rebase,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]

@[simp] theorem rebase_gapTwo (start : V → Fin m → ℕ) (I : V → Prop) :
    gapTwo (F.rebase Z₂ Z₃) start I = gapTwo F start I := by
  have h (s : V → ℕ) : (F.rebase Z₂ Z₃).frozenTwo s - Matrix.of ((F.rebase Z₂ Z₃).two 0) =
      F.frozenTwo s - Matrix.of (F.two 0) := by
    ext x y
    simp only [Matrix.sub_apply,frozenTwo,Matrix.of_apply,rebase,sub_self,zero_add,add_sub_cancel_right]
  simp only [gapTwo,h]

@[simp] theorem rebase_gapThree (start : V → Fin m → ℕ) (I : V → Prop) :
    gapThree (F.rebase Z₂ Z₃) start I = gapThree F start I := by
  have h (s : V → ℕ) : (F.rebase Z₂ Z₃).frozenThree s - initThree (F.rebase Z₂ Z₃) =
      F.frozenThree s - initThree F := by
    ext x y
    simp only [initThree,Matrix.sub_apply,frozenThree,Matrix.of_apply,
      rebase,sub_self,zero_add,add_sub_cancel_right]
  simp only [gapThree,h]

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
