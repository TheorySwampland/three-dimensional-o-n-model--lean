module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Second
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Quad
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The fourth sums of the frozen second cumulants over the cells of a slot, in moments.
Only the martingale part needs the direct sum of the cells; the other terms are bounded cell by
cell. See positive/pinch.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {K m : ℕ} {Ω V τ : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype τ]
  [DecidableEq τ] {T : Schatten.Tree Ω}

omit [Fintype V] [DecidableEq V] in
theorem quad_direct {R C : Type} [Fintype R] [Fintype C] [DecidableEq C] (P : τ → R → C → Prop)
    (M : Matrix R C ℝ) : quad (fun t => norm 4 (keep (P t) M)) = norm 4 (direct P M) := by
  refine (pow_left_inj₀ (quad_nonneg _) (norm_nonneg 4 _) four_ne_zero).mp ?_
  rw [quad_pow, direct_four]

omit [DecidableEq τ] in
/-- The fourth sum of a linear bound with three terms. -/
theorem quad_three {w x y z : τ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hw : ∀ t, 0 ≤ w t) (h : ∀ t, w t ≤ a * x t + b * y t + c * z t) :
    quad w ≤ a * quad x + b * quad y + c * quad z := by
  refine (quad_mono hw h).trans ((quad_add_le _ _).trans ?_)
  refine add_le_add ((quad_add_le _ _).trans ?_) (quad_smul hc z).le
  exact add_le_add (quad_smul ha x).le (quad_smul hb y).le

/-- The fourth sums over the cells `I`. The numbers `k₂`, `k₃` bound the fourth sums of the start. -/
theorem fourth_order (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V τ : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype τ] [DecidableEq τ]
      {T : Schatten.Tree Ω}, T.Regular κ → ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → ∀ (I : τ → V → Prop) {ε₁ k₂ k₃ : ℝ},
        0 ≤ ε₁ → √2 * √l * ε₁ ≤ 1/2 → 0 ≤ k₂ → 0 ≤ k₃ →
        (∀ ω t, norm 4 ((F ω).rowOne fun x => start x t) ≤ ε₁) →
        (∀ ω, quad (fun t => norm 4 (keep (fun _ y => I t y) (Matrix.of ((F ω).two 0)))) ≤ k₂) →
        (∀ ω, quad (fun t => startThree (F ω) (I t)) ≤ k₃) →
        T.moment (4*r) (fun ω => quad fun t => root fun u => norm 4 (keep (fun _ y => I t y)
          ((F ω).frozenTwo fun x => start x u))) ≤
          C * (k₂ + k₃ + T.moment (4*r) (fun ω => quad fun t => gapThree (F ω) start (I t)) +
            T.moment (4*r) (fun ω => quad fun t => errTwo (F ω) m (δ₂ ω) l N (I t)) +
              ε₁ * T.moment (4*r) (fun ω => quad fun t => errOne (F ω) m (δ₁ ω) l N (I t))) := by
  obtain ⟨a,ha,h₂⟩ := direct_moment r hr hκ
  set L := √2 * √l
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  refine ⟨2 + 8 * a * (1 + L), by positivity, fun {Ω V τ} _ _ _ _ _ {T} hT {K m N ε} hε
    {F c step start γ δ₁ δ₂} H I {ε₁ k₂ k₃} e₁ hs p₂ p₃ r₁ s₂ s₃ => ?_⟩
  have hp : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set G₃ := T.moment (4*r) fun ω => quad fun t => gapThree (F ω) start (I t)
  set E₂ := T.moment (4*r) fun ω => quad fun t => errTwo (F ω) m (δ₂ ω) l N (I t)
  set E₁ := T.moment (4*r) fun ω => quad fun t => errOne (F ω) m (δ₁ ω) l N (I t)
  have hG₃ : 0 ≤ G₃ := T.moment_nonneg _ _
  have hE₂ : 0 ≤ E₂ := T.moment_nonneg _ _
  have hE₁ : 0 ≤ E₁ := T.moment_nonneg _ _
  have rows (ω : Ω) (u : Fin m) : norm 4 (direct (fun t (_ : Fin K × V) y => I t y)
      (rowsTwo (F ω) fun x => start x u)) + norm 4 (direct (fun t (p : Fin K × V) _ => I t p.2)
        (rowsTwo (F ω) fun x => start x u)) ≤ 4 * L * quad (fun t => gapThree (F ω) start (I t)) +
          4 * L * quad (fun t => startThree (F ω) (I t)) +
            4 * quad fun t => errTwo (F ω) m (δ₂ ω) l N (I t) := by
    have h1 (t : τ) := rowsTwo_phase (H.observed ω) (H.symmetric ω) (H.drift ω) (I t) u
    rw [← quad_direct, ← quad_direct]
    have h2 := quad_three (a := 2 * L) (b := 2 * L) (c := 2) (by positivity) (by positivity)
      zero_le_two (fun t => norm_nonneg 4 (keep (fun (_ : Fin K × V) y => I t y)
        (rowsTwo (F ω) fun x => start x u))) fun t => by
        have h3 := norm_nonneg 4 (keep (fun (p : Fin K × V) _ => I t p.2)
          (rowsTwo (F ω) fun x => start x u))
        have h4 := h1 t
        change norm 4 _ ≤ 2 * L * gapThree (F ω) start (I t) + 2 * L * startThree (F ω) (I t) +
          2 * errTwo (F ω) m (δ₂ ω) l N (I t)
        linarith
    have h3 := quad_three (a := 2 * L) (b := 2 * L) (c := 2) (by positivity) (by positivity)
      zero_le_two (fun t => norm_nonneg 4 (keep (fun (p : Fin K × V) _ => I t p.2)
        (rowsTwo (F ω) fun x => start x u))) fun t => by
        have h3 := norm_nonneg 4 (keep (fun (_ : Fin K × V) y => I t y)
          (rowsTwo (F ω) fun x => start x u))
        have h4 := h1 t
        change norm 4 _ ≤ 2 * L * gapThree (F ω) start (I t) + 2 * L * startThree (F ω) (I t) +
          2 * errTwo (F ω) m (δ₂ ω) l N (I t)
        linarith
    linarith
  have noise : T.moment (4*r) (fun ω => root fun u => norm 4 (direct (fun t _ y => I t y)
      ((F ω).noiseTwo fun x => start x u))) ≤ a * (4 * L * G₃ + 4 * E₂ + 4 * L * k₃) := by
    refine moment_root_le T hr (by positivity) fun u => ?_
    refine (h₂ hT hε (fun x => start x u) (fun t _ y => I t y) H.strength (H.known_two _)
      fun ω => (H.symmetric ω).second).trans (mul_le_mul_of_nonneg_left ?_ ha)
    have h := moment_four (T := T) hp (X := fun ω => norm 4 (direct (fun t (_ : Fin K × V) y => I t y)
      (rowsTwo (F ω) fun x => start x u)) + norm 4 (direct (fun t (p : Fin K × V) _ => I t p.2)
        (rowsTwo (F ω) fun x => start x u)))
      (Y := fun ω => quad fun t => gapThree (F ω) start (I t))
      (Z := fun ω => quad fun t => errTwo (F ω) m (δ₂ ω) l N (I t)) (W := fun _ => 0) (U := fun _ => 0)
      (a := 4 * L) (b := 4) (c := 0) (d := 0) (e := 4 * L * k₃) (by positivity) (by norm_num)
      le_rfl le_rfl (by positivity) (fun ω => add_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _))
      fun ω => by
        have h4 := rows ω u
        have h5 := mul_le_mul_of_nonneg_left (s₃ ω) (show 0 ≤ 4 * L by positivity)
        linarith
    simp only [zero_mul, add_zero] at h
    exact h
  have path (ω : Ω) : quad (fun t => root fun u => norm 4 (keep (fun _ y => I t y)
      ((F ω).frozenTwo fun x => start x u))) ≤ 2 * root (fun u => norm 4 (direct (fun t _ y => I t y)
        ((F ω).noiseTwo fun x => start x u))) +
          2 * ε₁ * quad (fun t => errOne (F ω) m (δ₁ ω) l N (I t)) + 2 * k₂ := by
    have h1 := quad_three (a := 2) (b := 2 * ε₁) (c := 2) zero_le_two (by positivity) zero_le_two
      (fun t => root_nonneg fun u => norm 4 (keep (fun _ y => I t y)
        ((F ω).frozenTwo fun x => start x u)))
      (x := fun t => root fun u => norm 4 (keep (fun _ y => I t y)
        ((F ω).noiseTwo fun x => start x u))) (y := fun t => errOne (F ω) m (δ₁ ω) l N (I t))
      (z := fun t => norm 4 (keep (fun _ y => I t y) (Matrix.of ((F ω).two 0)))) fun t => by
        have h2 := root_two_le (F ω) start (I t)
        have h3 := gapTwo_le (H.observed ω) (I t) e₁ (r₁ ω) hs
        have h4 := mul_le_mul_of_nonneg_right hs
          (norm_nonneg 4 (keep (fun _ y => I t y) (Matrix.of ((F ω).two 0))))
        linarith
    have h2 := quad_root_le fun (u : Fin m) t => norm 4 (keep (fun _ y => I t y)
      ((F ω).noiseTwo fun x => start x u))
    simp only [quad_direct (fun t (_ : V) y => I t y)] at h2
    have h3 := s₂ ω
    linarith
  have h := moment_four (T := T) hp (W := fun _ => 0) (U := fun _ => 0) (c := 0) (d := 0)
    zero_le_two (show 0 ≤ 2 * ε₁ by positivity) le_rfl le_rfl (show 0 ≤ 2 * k₂ by positivity)
    (fun ω => quad_nonneg _) fun ω => by
      have h1 := path ω
      simp only [zero_mul, add_zero]
      exact h1
  simp only [zero_mul, add_zero] at h
  refine h.trans ?_
  change 2 * _ + 2 * ε₁ * E₁ + 2 * k₂ ≤ _
  have u₁ : 0 ≤ a * L := by positivity
  have t₁ := mul_nonneg u₁ hG₃
  have t₂ := mul_nonneg u₁ hE₂
  have t₃ := mul_nonneg u₁ p₃
  have t₄ := mul_nonneg u₁ p₂
  have t₅ := mul_nonneg u₁ (mul_nonneg e₁ hE₁)
  have t₆ := mul_nonneg ha hG₃
  have t₇ := mul_nonneg ha hE₂
  have t₈ := mul_nonneg ha p₃
  have t₉ := mul_nonneg ha p₂
  have t₀ := mul_nonneg ha (mul_nonneg e₁ hE₁)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
