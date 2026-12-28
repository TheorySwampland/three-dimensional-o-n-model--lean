module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadratic

/-! The simultaneous induction over all fixed local word classes from
`heated/local.md`. Only finitely many steps are used for any requested
loss. Increasing the arity and separation exponent at one step is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter

/-- Each index represents a fixed class of local words, including a bound
on the arity, the size of their ball, and the separation exponent. Elements
of `F i S` already contain the factors `∏ dᵢ ^ Δ`. A finite enlargement of
the class supplies the quadratic coefficient at the next step. -/
structure Hierarchy (F : ℕ → ℝ → Set ℝ) (M : ℝ) : Prop where
  coarse : ∀ i, Bound (F i) M
  fixed : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ j Y B, Budget Y B ∧
    ∀ᶠ S : ℝ in atTop, ∀ v ∈ F i S, ∃ y ∈ Y S, ∃ w ∈ F j S,
      Transfer v y w (S ^ δ) (S ^ (-(10 : ℝ)))

/-- The exponent `s` works up to arbitrarily small losses for each
fixed class. No uniform constant in the number of legs is required. -/
def Decay (F : ℕ → ℝ → Set ℝ) (s : ℝ) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → Bound (F i) (-s + ε)

namespace Hierarchy

variable {F : ℕ → ℝ → Set ℝ} {M s : ℝ}

/-- The gain is half the remaining distance to the spatial dimension.
The finite tests are chosen before using the induction hypothesis. -/
theorem step (h : Hierarchy F M) (hs : s ≤ 3) (hd : Decay F s) :
    Decay F ((3+s)/2) := by
  intro i ε hε
  let δ := 2 * ε / 13
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨j, Y, B, hb, htest⟩ := h.fixed i δ hδ
  obtain ⟨A, hA, hy⟩ := hb.point hδ
  obtain ⟨C, hC, hw⟩ := hd j δ hδ
  refine ⟨3 * (A * (C + 1) + 1 + 1), by positivity, ?_⟩
  filter_upwards [htest, hy, hw, eventually_ge_atTop 1] with S ht hY hW hS v hv
  obtain ⟨y, hys, w, hws, tr⟩ := ht v hv
  have hbound := tr.bound hS hs hδ hA hC (hY y hys) (hW w hws)
  rwa [show -(3+s)/2 + 13*δ/2 = -((3+s)/2) + ε by unfold δ; ring] at hbound

/-- Start with the polynomial Wick bound and iterate the gain. -/
theorem iterate (h : Hierarchy F M) (k : ℕ) :
    Decay F (3 - (3 + max M 0) * (1/2 : ℝ)^k) := by
  induction k with
  | zero =>
    intro i ε hε
    apply (h.coarse i).mono
    rw [pow_zero, mul_one]
    linarith [le_max_left M 0]
  | succ k ih =>
    rw [show 3 - (3 + max M 0) * (1/2 : ℝ)^(k+1) =
      (3 + (3 - (3 + max M 0) * (1/2 : ℝ)^k))/2 by rw [pow_succ]; ring]
    exact h.step (sub_le_self _ (by positivity)) ih

/-- He4 at every fixed arity and separation exponent. -/
theorem decay (h : Hierarchy F M) : Decay F 3 := by
  intro i ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (3 + max M 0)
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := (ht.eventually_lt_const (half_pos hε)).exists
  exact (h.iterate k i _ (half_pos hε)).mono (by linarith)

end Hierarchy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
