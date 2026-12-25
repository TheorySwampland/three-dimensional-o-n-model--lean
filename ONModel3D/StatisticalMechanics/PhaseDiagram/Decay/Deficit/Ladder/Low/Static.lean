module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Fourth
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The static part of the second cumulants: the start, and the martingale whose coefficients
are the third cumulants at time zero. It is a path of its own with constant third cumulants, so its
fourth sums over the cells are bounded by those of the start. See positive/pinch.md (6), (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

section Path

variable {V : Type} {K : ℕ}

/-- The path with the constant third cumulants of time zero and without a drift. -/
def Flow.still (F : Flow V K) (γ : Fin K → ℝ) (site : Fin K → V) : Flow V K where
  two k x y := F.two 0 x y + ∑ j : Fin K with j.val < k, F.θ j * (γ j * F.three 0 (site j) x y)
  three _ := F.three 0
  first _ _ := 0
  second k x y := γ k * F.three 0 (site k) x y
  third _ _ _ _ := 0
  θ := F.θ
  τ := F.τ
  τ_le := F.τ_le
  two_succ k _ x y := by
    have h : (univ.filter fun j : Fin K => j.val < k.val+1) =
        insert k (univ.filter fun j : Fin K => j.val < k.val) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    rw [h, sum_insert (by simp)]
    ring
  three_succ k _ x y z := by ring

variable {F : Flow V K} {γ : Fin K → ℝ} {site : Fin K → V}

theorem still_symmetric (hF : F.Symmetric) : (F.still γ site).Symmetric where
  two k x y := by
    change F.two 0 x y + _ = F.two 0 y x + _
    rw [hF.two]
    congr 1
    exact sum_congr rfl fun j _ => by rw [hF.last]
  swap _ := hF.swap 0
  last _ := hF.last 0
  second k x y := by
    change γ k * F.three 0 (site k) x y = γ k * F.three 0 (site k) y x
    rw [hF.last]

theorem still_two_zero : (F.still γ site).two 0 = F.two 0 := by
  funext x y
  change F.two 0 x y + ∑ j : Fin K with j.val < 0, _ = _
  simp

theorem still_three (s : V → ℕ) : (F.still γ site).frozenThree s = initThree F := rfl

variable [Fintype V] [DecidableEq V] {m : ℕ}

theorem still_gapThree (start : V → Fin m → ℕ) (I : V → Prop) :
    gapThree (F.still γ site) start I = 0 := by
  have h (u : Fin m) : keep (fun x _ => I x) ((F.still γ site).frozenThree (fun x => start x u) -
      initThree (F.still γ site)) = 0 := by
    refine Matrix.ext fun x p => ?_
    have h1 : (F.still γ site).frozenThree (fun x => start x u) = initThree (F.still γ site) := rfl
    rw [h1, sub_self]
    simp only [keep, of_apply, Matrix.zero_apply, ite_self]
  simp only [gapThree, h, Schatten.norm_zero (show (1:ℝ) < 2 by norm_num)]
  simp [root]

theorem still_errTwo (l : ℝ) (N : ℕ) (I : V → Prop) :
    errTwo (F.still γ site) m (fun _ _ _ => 0) l N I = 0 := by
  have h1 : moveThree (F.still γ site) = 0 :=
    sum_eq_zero fun j _ => sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => by
      change (F.three 0 x y z - F.three 0 x y z)^2 = 0
      rw [sub_self, zero_pow two_ne_zero]
  have h2 : keep (fun (k : Fin K) (c : V × V) => I c.1 ∧ k.val < (F.still γ site).τ)
      (Matrix.of fun _ _ => (0:ℝ)) = 0 := by
    refine Matrix.ext fun x p => ?_
    simp only [keep, of_apply, Matrix.zero_apply, ite_self]
  rw [errTwo, h1, h2, Schatten.norm_zero (show (1:ℝ) < 2 by norm_num)]
  simp

omit [Fintype V] [DecidableEq V] in
theorem still_rowOne (s : V → ℕ) : (F.still γ site).rowOne s = 0 := by
  refine Matrix.ext fun k x => ?_
  change _ * (F.θ k * 0) = _
  rw [mul_zero, mul_zero]; rfl

omit [Fintype V] [DecidableEq V] in
/-- The path without a drift is observed like the given one. -/
theorem still_observed {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ} {δ₁ : Fin K → V → ℝ}
    {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ} (h : Observed F step start γ δ₁ δ₂ l N) :
    Observed (F.still γ fun k => (step.symm k).1) step start γ
      (fun k x => -(γ k * (F.still γ fun k => (step.symm k).1).two k.val (step.symm k).1 x))
      (fun _ _ _ => 0) l N where
  sweep := h.sweep
  short := h.short
  nonneg := h.nonneg
  gain := h.gain
  strength := h.strength
  first k x := by change (0:ℝ) = _; ring
  second k x y := by
    change γ k * F.three 0 (step.symm k).1 x y = γ k * F.three 0 (step.symm k).1 x y + 0
    rw [add_zero]

end Path

/-- The fourth sums of the static part over the cells `I` are bounded by the start alone. -/
theorem still_fourth (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V τ : Type} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype τ] [DecidableEq τ]
      {T : Schatten.Tree Ω}, T.Regular κ → ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → (∀ k : Fin K, T.Known k.val fun ω => γ ω k) →
        (∀ ω ω', (F ω).three 0 = (F ω').three 0) → ∀ (I : τ → V → Prop) {k₂ k₃ : ℝ}, 0 ≤ k₂ → 0 ≤ k₃ →
        (∀ ω, quad (fun t => norm 4 (keep (fun _ y => I t y) (Matrix.of ((F ω).two 0)))) ≤ k₂) →
        (∀ ω, quad (fun t => startThree (F ω) (I t)) ≤ k₃) →
        T.moment (4*r) (fun ω => quad fun t => root fun u => norm 4 (keep (fun _ y => I t y)
          (((F ω).still (γ ω) fun k => (step.symm k).1).frozenTwo fun x => start x u))) ≤
            C * (k₂ + k₃) := by
  obtain ⟨C,hC,h⟩ := fourth_order r hr hκ l
  refine ⟨C,hC,fun {Ω V τ} _ _ _ _ _ {T} hT {K m N ε} hε {F c step start γ δ₁ δ₂} H hγ h0 I {k₂ k₃}
    p₂ p₃ s₂ s₃ => ?_⟩
  let F' (ω : Ω) : Flow V K := (F ω).still (γ ω) fun k => (step.symm k).1
  have H' : Family T ε F' c step start γ (fun ω k x => -(γ ω k * (F' ω).two k.val (step.symm k).1 x))
      (fun _ _ _ _ => 0) l N := by
    refine ⟨fun ω => still_observed (H.observed ω),fun ω => still_symmetric (H.symmetric ω),
      fun _ _ _ _ => rfl,H.strength,fun k ω ω' hs => ?_⟩
    have h1 : ((c k ω, k.val < (F ω).τ), ((F ω).second k, (F ω).third k)) =
        ((c k ω', k.val < (F ω').τ), ((F ω').second k, (F ω').third k)) := H.known k ω ω' hs
    have h2 : γ ω k = γ ω' k := hγ k ω ω' hs
    have h3 : (c k ω, k.val < (F ω).τ) = (c k ω', k.val < (F ω').τ) := congrArg Prod.fst h1
    refine Prod.ext h3 (Prod.ext ?_ rfl)
    funext x y
    change γ ω k * (F ω).three 0 _ x y = γ ω' k * (F ω').three 0 _ x y
    rw [h2, h0 ω ω']
  have h1 := h hT hε H' I (ε₁ := 0) le_rfl (by rw [mul_zero]; norm_num) p₂ p₃
    (fun ω t => by
      rw [still_rowOne, Schatten.norm_zero (by norm_num)])
    (fun ω => by
      have h2 := s₂ ω
      simp only [F', still_two_zero]
      exact h2) fun ω => s₃ ω
  simp only [F', still_gapThree, still_errTwo, zero_mul, add_zero] at h1
  have h2 : quad (fun _ : τ => (0:ℝ)) = 0 := le_antisymm (quad_le le_rfl (by simp)) (quad_nonneg _)
  have h3 : T.moment (4*r) (fun _ => (0:ℝ)) = 0 := T.moment_zero (by positivity)
  simp only [h2, h3, add_zero] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
