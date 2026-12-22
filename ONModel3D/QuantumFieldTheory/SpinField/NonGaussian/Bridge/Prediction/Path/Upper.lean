module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path.Barrier

/-! Continuous upper approximants obtained by disclosing finitely
many jumps. A positive margin will be removed after the clone limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path

open Filter MeasureTheory
open scoped Topology ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Bridge.Graph I E} {T F H : I → (I → ℝ) → ℝ} {q : I → ℝ}

def upper (g : Bridge.Graph I E) (T : I → (I → ℝ) → ℝ) (C : ℝ) :
    ℕ → I → (I → ℝ) → ℝ
  | 0 => cap g C
  | n+1 => next g T (upper g T C n)

variable {C ε : ℝ}

theorem upper_regular (g : Bridge.Graph I E) (ht : Regular T) (hc : 0 ≤ C) (n : ℕ) :
    Regular (upper g T C n) := by
  induction n with
  | zero => exact cap_regular g hc
  | succ n ih => exact ht.next ih g

theorem upper_le (g : Bridge.Graph I E) (ht : Regular T) (hc : 0 ≤ C)
    (hb : ∀ i q, 0 ≤ q → q ≤ 1 → T i q ≤ C) (n : ℕ) :
    Le (upper g T C (n+1)) (upper g T C n) := by
  induction n with
  | zero => exact cap_le g hc ht hb
  | succ n ih =>
    exact next_mono g ht (upper_regular _ ht hc _) (upper_regular _ ht hc _) ih

def bump (g : Bridge.Graph I E) (F : I → (I → ℝ) → ℝ) (ε : ℝ) (i : I) (q : I → ℝ) :=
  F i q + ε * barrier g q

def drift (g : Bridge.Graph I E) (T F : I → (I → ℝ) → ℝ) (ε : ℝ) (i : I) (q : I → ℝ) :=
  rate g T F i q + (g.maxRate+1) * (ε * barrier g q)

structure Upper (g : Bridge.Graph I E) (T U D : I → (I → ℝ) → ℝ) (ε : ℝ) : Prop where
  reg : Regular U
  cont : ∀ i, Continuous (D i)
  gap : ∀ i q, 0 ≤ q → q ≤ 1 → rate g T U i q + ε ≤ D i q
  change : ∀ i q x y,
    U i (Function.update q i y) - U i (Function.update q i x) =
      ∫ t in x..y, D i (Function.update q i t)

theorem bumped (g : Bridge.Graph I E) (ht : Regular T) (hc : 0 ≤ C)
    (hb : ∀ i q, 0 ≤ q → q ≤ 1 → T i q ≤ C) (n : ℕ) (he : 0 ≤ ε) :
    Upper g T (bump g (upper g T C (n+1)) ε) (drift g T (upper g T C n) ε) ε := by
  have hf := upper_regular g ht hc n
  have hf' := upper_regular g ht hc (n+1)
  have hd := continuous_rate g ht.1 hf.1
  have hs : Continuous (fun q => (g.maxRate+1) * (ε * barrier g q)) :=
    continuous_const.mul (continuous_const.mul (barrier_cont _))
  refine ⟨⟨fun i => (hf'.1 i).add (continuous_const.mul (barrier_cont _)),
    fun _ _ h₀ h₁ => add_nonneg (hf'.2 _ _ h₀ h₁)
      (mul_nonneg he (barrier_pos _ _).le)⟩,fun i => (hd i).add hs,?_,?_⟩
  · intro i q h₀ h₁
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (upper_le g ht hc hb n j q h₀ h₁) (g.jump_nonneg i j)
    unfold drift rate bump
    simp only [mul_add,Finset.sum_add_distrib]
    linarith only [hle,barrier_rate g he i h₀]
  intro i q x y
  have hr := (along (hd i) i q).intervalIntegrable (μ := volume)
  have hh := (along hs i q).intervalIntegrable (μ := volume)
  simp only [bump,upper,next,Function.update_self,Function.update_idem,drift]
  rw [intervalIntegral.integral_add (hr x y) (hh x y),barrier_step]
  linarith only [intervalIntegral.integral_add_adjacent_intervals (hr 0 x) (hr x y)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Path
end
