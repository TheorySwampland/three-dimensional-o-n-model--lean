module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Pinch.Window
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Static fourth sums at an individual phase and in fourth mean over phases. This is the
version needed for cuts finer than the spacing of the faces in positive/pinch.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {m : ℕ}

/-- The fourth mean over phases. -/
def fourthMean (X : Fin m → ℝ) : ℝ := √(root fun u => X u ^ 2)

theorem fourthMean_pow (X : Fin m → ℝ) : fourthMean X ^ 4 = (∑ u, X u ^ 4) / m := by
  rw [fourthMean, show 4 = 2*2 from rfl, pow_mul, Real.sq_sqrt (root_nonneg _), root_sq]
  simp only [pow_mul]

theorem moment_fourthMean {Ω : Type} [Fintype Ω] (T : Schatten.Tree Ω) {r : ℕ} (hr : 1 ≤ r)
    {X : Fin m → Ω → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ u, T.moment (4*r) (X u) ≤ A) :
    T.moment (4*r) (fun ω => fourthMean fun u => X u ω) ≤ A := by
  have hr' : (0:ℝ) < 4*r := by positivity
  have hc : (4*r:ℝ) = ((4*r : ℕ) : ℝ) := by push_cast; rfl
  rw [T.moment_le_iff hr' hA]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [fourthMean, root, univ_eq_empty, sum_empty, zero_div, Real.sqrt_zero, abs_zero,
      Real.zero_rpow hr'.ne', T.mean_const]
    exact Real.rpow_nonneg hA _
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 (ω : Ω) : |fourthMean fun u => X u ω| ^ (4*r:ℝ) ≤
      ∑ u, (1/m:ℝ) * |X u ω| ^ (4*r:ℝ) := by
    rw [hc]
    have ha (x : ℝ) : |x| ^ 4 = x ^ 4 := (even_two_mul 2).pow_abs _
    simp only [Real.rpow_natCast, pow_mul, ha, fourthMean_pow, one_div]
    have h2 := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ : Fin m => (1/m:ℝ))
      (fun u => X u ω ^ 4) (fun _ _ => by positivity) (by simp [hm'])
      (fun _ _ => (even_two_mul 2).pow_nonneg _) r
    rw [← mul_sum, one_div, inv_mul_eq_div] at h2
    exact h2
  refine (Schatten.Tree.mean_mono h1).trans ?_
  rw [T.mean_sum]
  simp only [T.mean_mul]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ((T.moment_le_iff hr' hA).mp (h u))
    (by positivity : (0:ℝ) ≤ 1/m)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The first static matrix prior to the triangular projection, at any given phase.
The common multiplier is the one in the original family. -/
theorem initialPhase_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V α : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
      {T : Schatten.Tree Ω}, T.Regular κ → ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → (∀ k : Fin K, T.Known k.val fun ω => γ ω k) →
        (∀ ω ω', (F ω).three 0 = (F ω').three 0) → ∀ (I : α → V → Prop) {k₂ k₃ : ℝ}, 0 ≤ k₂ → 0 ≤ k₃ →
        (∀ ω, quad (fun t => norm 4 (keep (fun _ y => I t y) (Matrix.of ((F ω).two 0)))) ≤ k₂) →
        (∀ ω, quad (fun t => startThree (F ω) (I t)) ≤ k₃) →
        ∀ u, T.moment (4*r) (fun ω => quad fun t => norm 4 (keep (fun _ y => I t y)
          (initialPhase (F ω) step start (γ ω) u))) ≤ C * (k₂ + k₃) := by
  obtain ⟨D,hD,h⟩ := direct_moment r hr hκ
  let L := 2 * (√2 * √l)
  have hL : 0 ≤ L := by positivity
  refine ⟨1 + D * (2*L), by positivity, fun {Ω V α} _ _ _ _ _ {T} hT {K m N ε} hε
    {F c step start γ δ₁ δ₂} H hγ h0 I {k₂ k₃} p₂ p₃ s₂ s₃ u => ?_⟩
  let G (ω : Ω) := (F ω).still (γ ω) fun k => (step.symm k).1
  let s : V → ℕ := fun x => start x u
  let P : α → V → V → Prop := fun t _ y => I t y
  have hp : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hp' : (0:ℝ) < 4*r := by positivity
  have hknown (k : Fin K) : T.Known k.val fun ω => c k ω • coefTwo (G ω) s k := by
    intro ω ω' hs
    have h1 : ((c k ω, k.val < (F ω).τ), ((F ω).second k, (F ω).third k)) =
        ((c k ω', k.val < (F ω').τ), ((F ω').second k, (F ω').third k)) := H.known k ω ω' hs
    have h2 : γ ω k = γ ω' k := hγ k ω ω' hs
    simp only [Prod.mk.injEq] at h1
    ext x y
    simp only [G, coefTwo, Flow.on, Flow.still, Matrix.smul_apply, of_apply, h1.1.1, h1.1.2, h2, h0 ω ω']
  have rows (ω : Ω) :
      norm 4 (direct (fun t (_ : Fin K × V) y => I t y) (rowsTwo (G ω) s)) +
      norm 4 (direct (fun t (q : Fin K × V) _ => I t q.2) (rowsTwo (G ω) s)) ≤ 2*L*k₃ := by
    have h1 (t : α) : norm 4 (keep (fun _ y => I t y) (rowsTwo (G ω) s)) +
        norm 4 (keep (fun q _ => I t q.2) (rowsTwo (G ω) s)) ≤ L * startThree (F ω) (I t) := by
      have h2 := rowsTwo_phase (still_observed (H.observed ω)) (still_symmetric (H.symmetric ω))
        (fun _ _ _ => rfl) (I t) u
      simp only [still_gapThree, still_errTwo, zero_add, add_zero] at h2
      rw [mul_assoc]
      exact h2
    rw [← quad_direct, ← quad_direct, show 2*L*k₃ = L*k₃ + L*k₃ by ring]
    have h2 := mul_le_mul_of_nonneg_left (s₃ ω) hL
    rw [← quad_smul hL] at h2
    exact add_le_add ((quad_mono (fun _ => norm_nonneg 4 _) fun t =>
      (le_add_of_nonneg_right (norm_nonneg 4 _)).trans (h1 t)).trans h2)
      ((quad_mono (fun _ => norm_nonneg 4 _) fun t =>
        (le_add_of_nonneg_left (norm_nonneg 4 _)).trans (h1 t)).trans h2)
  have noise := (h hT hε (F := G) s P H.strength hknown
    (fun ω => (still_symmetric (H.symmetric ω)).second)).trans
      (mul_le_mul_of_nonneg_left (T.moment_le_of_le hp' (fun ω => by
        rw [abs_of_nonneg (add_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _))]
        exact rows ω) (by positivity)) hD)
  have h1 (ω : Ω) : quad (fun t => norm 4 (keep (P t)
      (initialPhase (F ω) step start (γ ω) u))) ≤ k₂ + norm 4 (direct P ((G ω).noiseTwo s)) := by
    rw [quad_direct]
    change norm 4 (direct P ((G ω).frozenTwo s)) ≤ _
    rw [Flow.frozenTwo_eq, show (G ω).rowOne s = 0 from still_rowOne _, transpose_zero,
      Matrix.zero_mul, sub_zero, direct_add]
    refine (Schatten.norm_add_le (by norm_num) _ _).trans (add_le_add ?_ le_rfl)
    rw [← quad_direct, show (G ω).two 0 = (F ω).two 0 from still_two_zero]
    exact s₂ ω
  have h2 := Tree.moment_mono (T := T) hp'.le (X := fun ω => quad fun t => norm 4 (keep (P t)
      (initialPhase (F ω) step start (γ ω) u))) (Y := fun ω => k₂ + norm 4 (direct P
        ((G ω).noiseTwo s))) fun ω => by
    rw [abs_of_nonneg (quad_nonneg _), abs_of_nonneg (add_nonneg p₂ (norm_nonneg 4 _))]
    exact h1 ω
  refine h2.trans ((T.moment_add_le hp _ _).trans ?_)
  rw [T.moment_const hp', abs_of_nonneg p₂]
  exact (add_le_add le_rfl noise).trans (by nlinarith [mul_nonneg (mul_nonneg hD hL) p₂])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
