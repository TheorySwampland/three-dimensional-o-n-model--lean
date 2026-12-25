module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cross
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Row.System

/-! The rows of a fixed future on one stretch of time, positive/controller.md, the section on the
rows which end at their order. The stretch is given by an adapted condition; before and after
it all matrices are set to zero, and the two jumps are last steps of segments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Finset Matrix

variable {Ω n X : Type} {e : n → ℕ} {c c' : n → ℝ} {p : n → X}

/-- The value of a family on a condition. -/
def held {E : Type} [Zero E] (on : ℕ → Ω → Prop) (M : ℕ → Ω → E) (j : ℕ) (ω : Ω) : E := by
  classical exact if on j ω then M j ω else 0

/-- The value of a family on two successive steps with the condition. -/
def inner {E : Type} [Zero E] (on : ℕ → Ω → Prop) (M : ℕ → Ω → E) (j : ℕ) (ω : Ω) : E := by
  classical exact if on j ω ∧ on (j+1) ω then M j ω else 0

section Value

variable {E : Type} [Zero E] {on : ℕ → Ω → Prop} {M : ℕ → Ω → E} {j : ℕ} {ω : Ω}

theorem held_on (h : on j ω) : held on M j ω = M j ω := by rw [held,ite_eq_left h]

theorem held_off (h : ¬ on j ω) : held on M j ω = 0 := by rw [held,ite_eq_right h]

theorem inner_on (h : on j ω) (h' : on (j+1) ω) : inner on M j ω = M j ω := by
  rw [inner,ite_eq_left ⟨h,h'⟩]

theorem inner_off (h : ¬ (on j ω ∧ on (j+1) ω)) : inner on M j ω = 0 := by rw [inner,ite_eq_right h]

variable [Fintype Ω] {T : Tree Ω}

theorem held_known (h : T.Known j (on j)) (hM : T.Known j (M j)) : T.Known j (held on M j) :=
  fun ω ω' hs => by
    have h₁ : on j ω = on j ω' := h ω ω' hs
    by_cases h₂ : on j ω
    · rw [held_on h₂,held_on (h₁ ▸ h₂),hM ω ω' hs]
    · rw [held_off h₂,held_off (h₁ ▸ h₂)]

theorem inner_known (h : T.Known j (on j)) (h' : T.Known (j+1) (on (j+1)))
    (hM : T.Known (j+1) (M j)) : T.Known (j+1) (inner on M j) := fun ω ω' hs => by
  have h₁ : on j ω = on j ω' := h ω ω' (T.anti j.le_succ hs)
  have h₂ : on (j+1) ω = on (j+1) ω' := h' ω ω' hs
  by_cases h₃ : on j ω ∧ on (j+1) ω
  · rw [inner_on h₃.1 h₃.2,inner_on (h₁ ▸ h₃.1) (h₂ ▸ h₃.2),hM ω ω' hs]
  · rw [inner_off h₃,inner_off (h₁ ▸ h₂ ▸ h₃)]

end Value

variable [Fintype n] [DecidableEq n]

/-- The Cauchy inequality for a current rectangle whose rows are alive. -/
theorem cross_cauchy {G : ℕ → X → X → ℝ} (hG : ∀ k, Kernel (G k)) {j : ℕ}
    (hc : ∀ a, c a ≠ 0 → j ≤ e a) (y x : n → ℝ) (hx : ∀ b, e b < j → x b = 0) :
    (y ⬝ᵥ cross e c c' p G j *ᵥ x) ^ 2 ≤
      (y ⬝ᵥ frozen e c p G j *ᵥ y) * (x ⬝ᵥ cut e j (frozen e c' p G j) *ᵥ x) := by
  have h₀ : (cut e j (frozen e (fun _ => 1) p G j)).PosSemidef := frozen_cut_pos hG j
  obtain ⟨W,hW,hW'⟩ := exists_root h₀
  have h₁ (c c' : n → ℝ) (y x : n → ℝ) (hy : ∀ a, e a < j → c a * y a = 0)
      (hx : ∀ b, e b < j → c' b * x b = 0) : y ⬝ᵥ cross e c c' p G j *ᵥ x =
        (W *ᵥ fun a => c a * y a) ⬝ᵥ (W *ᵥ fun b => c' b * x b) := by
    have h₂ (u v : n → ℝ) : (W *ᵥ u) ⬝ᵥ (W *ᵥ v) = u ⬝ᵥ (W * W) *ᵥ v := by
      rw [← mulVec_mulVec,dotProduct_mulVec u W,← mulVec_transpose,posSemidef_transpose hW]
    rw [h₂,hW']
    simp only [dotProduct,mulVec,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [cross,cut,frozen,of_apply]
    by_cases ha : j ≤ e a
    · by_cases hb : j ≤ e b
      · rw [ite_eq_left ⟨ha,hb⟩]
        ring
      · rw [ite_eq_right fun h => hb h.2]
        linear_combination (y a * c a * G (min j (min (e a) (e b))) (p a) (p b)) * hx b (not_le.mp hb)
    · rw [ite_eq_right fun h => ha h.1]
      linear_combination (c' b * G (min j (min (e a) (e b))) (p a) (p b) * x b) * hy a (not_le.mp ha)
  have hy : ∀ a, e a < j → c a * y a = 0 := fun a ha => by
    by_cases h : c a = 0
    · rw [h,zero_mul]
    · exact absurd (hc a h) (not_le.mpr ha)
  have hx' (b : n) (hb : e b < j) : c' b * x b = 0 := by rw [hx b hb,mul_zero]
  have h₂ := h₁ c c' y x hy hx'
  have h₄ : x ⬝ᵥ cut e j (frozen e c' p G j) *ᵥ x =
      (W *ᵥ fun b => c' b * x b) ⬝ᵥ (W *ᵥ fun b => c' b * x b) := by
    rw [← h₁ c' c' x x hx' hx',cross_self]
    simp only [dotProduct,mulVec]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : j ≤ e a
    · congr 1
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : j ≤ e b
      · rw [cut,of_apply,ite_eq_left ⟨ha,hb⟩]
      · rw [hx b (not_le.mp hb),mul_zero,mul_zero]
    · rw [hx a (not_le.mp ha),zero_mul,zero_mul]
  have h₅ : y ⬝ᵥ frozen e c p G j *ᵥ y = (W *ᵥ fun a => c a * y a) ⬝ᵥ (W *ᵥ fun a => c a * y a) := by
    rw [← h₁ c c y y hy hy,cross_self]
  rw [h₂,h₄,h₅]
  exact sum_mul_sq_le_sq_mul_sq _ _ _ |>.trans_eq (by simp only [dotProduct,sq])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
