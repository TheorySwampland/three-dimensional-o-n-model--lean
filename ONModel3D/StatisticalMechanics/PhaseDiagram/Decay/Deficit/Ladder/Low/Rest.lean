module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Static
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Plain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The second cumulants without their static part have small moments in square norm, with one
restricted slot. The coefficients of the remaining martingale are the changes of the third cumulants
and the replies to the drift. See positive/pinch.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

section Path

variable {V : Type} {K : ℕ} (F : Flow V K) (γ : Fin K → ℝ) (site : Fin K → V) (s : V → ℕ)

/-- The coefficient of the noise without its static part. -/
def coefRest (k : Fin K) : Matrix V V ℝ := Matrix.of fun x y =>
  F.on s k x * F.on s k y * (F.second k x y - γ k * F.three 0 (site k) x y)

variable [Fintype V] [DecidableEq V] {m : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- The second cumulants minus their static part. -/
theorem frozen_sub_still : F.frozenTwo s - (F.still γ site).frozenTwo s =
    ∑ k, F.θ k • coefRest F γ site s k - (F.rowOne s)ᵀ * F.rowOne s := by
  have h1 := F.frozenTwo_eq s
  have h2 := (F.still γ site).frozenTwo_eq s
  rw [still_rowOne, transpose_zero, Matrix.zero_mul, sub_zero, still_two_zero] at h2
  have h3 : F.noiseTwo s - (F.still γ site).noiseTwo s = ∑ k, F.θ k • coefRest F γ site s k := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.sub_apply, Matrix.sum_apply]
    simp only [Flow.noiseTwo, of_apply, Matrix.smul_apply, smul_eq_mul, coefRest]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    change _ - F.on s k x * F.on s k y * (F.θ k * (γ k * F.three 0 (site k) x y)) = _
    ring
  rw [h1, h2, ← h3]
  abel

/-- The part of the second cumulants which is not static, frozen at the phases. -/
def gapRest (start : V → Fin m → ℕ) (I : V → Prop) : ℝ := root fun u => norm 2 (keep (fun _ y => I y)
  (F.frozenTwo (fun x => start x u) - (F.still γ site).frozenTwo fun x => start x u))

variable {F γ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
  {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l : ℝ} {N : ℕ}

/-- The rows of the remaining coefficients at the ends of any phase. -/
theorem restRows_le (h : Observed F step start γ δ₁ δ₂ l N) (hF : F.Symmetric)
    (hδ : ∀ k x y, δ₂ k x y = δ₂ k y x) (I : V → Prop) (t : Fin m) :
    norm 2 (noiseRows F.θ fun k => keep (fun _ y => I y)
      (coefRest F γ (fun k => (step.symm k).1) (fun x => start x t) k)) ≤
        √l * gapThree F start I + errTwo F m δ₂ l N I := by
  classical
  let κ : ℕ → Matrix (V × V) V ℝ := fun k => Matrix.of fun q y =>
    F.three k q.1 q.2 y - F.three 0 q.1 q.2 y
  let D : Fin m → Matrix V (V × V) ℝ := fun u => F.frozenThree (fun x => start x u) - initThree F
  let S : Fin m → Matrix (V × V) V ℝ := fun u => Matrix.of fun q y => D u q.1 (q.2,y)
  have h1 := endRows_two (Z := V) (C := V) (n := V) step start h.sweep.before h.short h.nonneg h.gain
    h.strength κ δ₂ (fun q => q.1.val < start q.2 t ∧ q.1.val < F.τ) (s := F.τ) (fun _ hq => hq.2)
    (fun x => start x t) (fun _ => 1) id (fun x => by simp [filter_eq']) S (fun x u z y hy ha => by
      have h2 := h.sweep.order x u y t hy
      have h2' := h.sweep.order x u z t ha.1
      have h3 := h.sweep.before x u
      have h4 : min (min (start x u) (min (start z u) (start y u))) F.τ = start x u := by
        have h5 : (step (x,u)).val < F.τ := ha.2
        omega
      simp only [S, D, κ, of_apply, Matrix.sub_apply, Flow.frozenThree, initThree, id, h4])
    fun _ y => I y
  have h2 : keep (fun (q : Fin K × V) y => I (id y)) (endRows step F.θ γ κ δ₂
      (fun q => q.1.val < start q.2 t ∧ q.1.val < F.τ) (fun x => start x t) (fun _ => 1) id) =
      noiseRows F.θ fun k => keep (fun _ y => I y)
        (coefRest F γ (fun k => (step.symm k).1) (fun x => start x t) k) := by
    refine Matrix.ext fun q y => ?_
    simp only [keep, endRows, noiseRows, coefRest, of_apply, κ, id, h.second, Flow.on]
    by_cases h3 : I y <;> by_cases h4 : q.1.val < start y t <;> by_cases h5 : q.1.val < start q.2 t <;>
      by_cases h6 : q.1.val < F.τ <;> simp only [h3, h4, h5, h6, and_self, and_true, and_false,
        ite_true, ite_false, mul_zero, zero_mul, one_mul]
    ring
  rw [h2] at h1
  have h3 (u : Fin m) : norm 2 (keep (fun (q : V × V) y => I y) (S u)) =
      norm 2 (keep (fun x _ => I x) (D u)) := by
    refine (sq_eq_sq₀ (norm_nonneg 2 _) (norm_nonneg 2 _)).mp ?_
    rw [norm_two_sq, norm_two_sq, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun q _ => ?_
    have h4 : D u q.1 (q.2,y) = D u y q := by
      simp only [D, Matrix.sub_apply, initThree, of_apply]
      rw [frozenThree_last hF, frozenThree_swap hF, hF.last, hF.swap]
    simp only [keep, S, of_apply, h4]
  have h5 : norm 2 (keep (fun (q : Fin K × V) y => I y ∧ (q.1.val < start q.2 t ∧ q.1.val < F.τ))
      (Matrix.of fun q x => δ₂ q.1 q.2 x)) ≤ norm 2 (keep (fun (k : Fin K) (c : V × V) => I c.1 ∧
        k.val < F.τ) (Matrix.of fun k c => δ₂ k c.1 c.2)) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 _) ?_
    rw [norm_two_sq, norm_two_sq, Fintype.sum_prod_type]
    refine sum_le_sum fun k _ => ?_
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
    simp only [keep, of_apply, hδ k x y]
    by_cases h6 : I y <;> by_cases h7 : k.val < start x t <;> by_cases h8 : k.val < F.τ <;>
      simp [h6, h7, h8, sq_nonneg]
  have h6 : ∑ j ∈ range F.τ, ∑ q, ∑ y, (κ (j+1) q y - κ j q y)^2 = moveThree F := by
    simp only [moveThree, Fintype.sum_prod_type, κ, of_apply, sub_sub_sub_cancel_right]
  rw [h6] at h1
  simp only [h3] at h1
  rw [errTwo, ← add_assoc]
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 zero_le_two))

end Path

/-- The moments of the second cumulants without their static part. -/
theorem rest_moment (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}, T.Regular κ →
      ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → (∀ k : Fin K, T.Known k.val fun ω => γ ω k) →
        (∀ ω ω', (F ω).three 0 = (F ω').three 0) → ∀ (I : V → Prop) {ε₁ κ₂ : ℝ}, 0 ≤ ε₁ → 0 ≤ κ₂ →
        (∀ ω t, norm 4 ((F ω).rowOne fun x => start x t) ≤ ε₁) →
        (∀ ω, norm 4 (keep (fun _ y => I y) (Matrix.of ((F ω).two 0))) ≤ κ₂) →
        T.moment (4*r) (fun ω => gapRest (F ω) (γ ω) (fun k => (step.symm k).1) start I) ≤
          C * (T.moment (4*r) (fun ω => gapThree (F ω) start I) +
            T.moment (4*r) (fun ω => errTwo (F ω) m (δ₂ ω) l N I) +
            ε₁ * (T.moment (4*r) (fun ω => gapTwo (F ω) start I) + κ₂ +
              T.moment (4*r) (fun ω => errOne (F ω) m (δ₁ ω) l N I))) := by
  obtain ⟨a,ha,h₂⟩ := square_moment r hr hκ
  set L := √2 * √l
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  have hl : 0 ≤ √l := Real.sqrt_nonneg l
  refine ⟨(a + 1) * (√l + L + 1), by positivity, fun {Ω V} _ _ _ {T} hT {K m N ε} hε
    {F c step start γ δ₁ δ₂} H hγ h0 I {ε₁ κ₂} e₁ p₂ r₁ s₂ => ?_⟩
  have hp : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  set G₃ := T.moment (4*r) fun ω => gapThree (F ω) start I
  set G₂ := T.moment (4*r) fun ω => gapTwo (F ω) start I
  set E₂ := T.moment (4*r) fun ω => errTwo (F ω) m (δ₂ ω) l N I
  set E₁ := T.moment (4*r) fun ω => errOne (F ω) m (δ₁ ω) l N I
  have hG₃ : 0 ≤ G₃ := T.moment_nonneg _ _
  have hG₂ : 0 ≤ G₂ := T.moment_nonneg _ _
  have hE₂ : 0 ≤ E₂ := T.moment_nonneg _ _
  have hE₁ : 0 ≤ E₁ := T.moment_nonneg _ _
  let site : Fin K → V := fun k => (step.symm k).1
  let B (u : Fin m) (ω : Ω) (k : Fin K) : Matrix V V ℝ := keep (fun _ y => I y)
    (coefRest (F ω) (γ ω) site (fun x => start x u) k)
  have hB (u : Fin m) (k : Fin K) : T.Known k.val fun ω => c k ω • B u ω k := fun ω ω' hs => by
    have h1 : ((c k ω, k.val < (F ω).τ), ((F ω).second k, (F ω).third k)) =
        ((c k ω', k.val < (F ω').τ), ((F ω').second k, (F ω').third k)) := H.known k ω ω' hs
    have h2 : γ ω k = γ ω' k := hγ k ω ω' hs
    simp only [Prod.mk.injEq] at h1
    refine Matrix.ext fun x y => ?_
    simp only [B, coefRest, keep, Flow.on, of_apply, Matrix.smul_apply, h1.1.1, h1.1.2, h1.2.1, h2,
      h0 ω ω']
  have noise : T.moment (4*r) (fun ω => root fun u => norm 2 (∑ k, (F ω).θ k • B u ω k)) ≤
      a * (√l * G₃ + E₂) := by
    refine moment_root_le T hr (by positivity) fun u => ?_
    refine (h₂ hT hε (θ := fun ω => (F ω).θ) (B := B u) H.strength (hB u)).trans
      (mul_le_mul_of_nonneg_left ?_ ha)
    have h := moment_four (T := T) hp (X := fun ω => norm 2 (noiseRows (F ω).θ (B u ω)))
      (Y := fun ω => gapThree (F ω) start I) (Z := fun ω => errTwo (F ω) m (δ₂ ω) l N I)
      (W := fun _ => 0) (U := fun _ => 0) (a := √l) (b := 1) (c := 0) (d := 0) (e := 0) hl zero_le_one
      le_rfl le_rfl le_rfl (fun ω => norm_nonneg 2 _) fun ω => by
        have h4 := restRows_le (H.observed ω) (H.symmetric ω) (H.drift ω) I u
        linarith
    simp only [zero_mul, add_zero, one_mul] at h
    exact h
  have h := moment_four (T := T) hp (X := fun ω => gapRest (F ω) (γ ω) site start I)
    (Y := fun ω => root fun u => norm 2 (∑ k, (F ω).θ k • B u ω k))
    (Z := fun ω => gapTwo (F ω) start I) (W := fun ω => errOne (F ω) m (δ₁ ω) l N I) (U := fun _ => 0)
    (a := 1) (b := ε₁ * L) (c := ε₁) (d := 0) (e := ε₁ * (L * κ₂)) zero_le_one (by positivity) e₁
    le_rfl (by positivity) (fun ω => root_nonneg _) fun ω => by
      have hb := errOne_nonneg (F := F ω) (m := m) (δ₁ := δ₁ ω) (l := l) (N := N) I
      have hg : 0 ≤ gapTwo (F ω) start I := root_nonneg _
      have h1 : gapRest (F ω) (γ ω) site start I ≤ root (fun u => norm 2 (∑ k, (F ω).θ k • B u ω k)) +
          ε₁ * (L * (gapTwo (F ω) start I + κ₂) + errOne (F ω) m (δ₁ ω) l N I) := by
        refine root_le (fun u => norm_nonneg 2 _) (mul_nonneg e₁ (add_nonneg (mul_nonneg hL
          (add_nonneg hg p₂)) hb)) fun u => ?_
        rw [frozen_sub_still, keep_sub, keep_sum]
        simp only [keep_smul]
        refine (Schatten.norm_sub_le (by norm_num) _ _).trans (add_le_add le_rfl ?_)
        refine (drift_two_le (F ω) _ I).trans (mul_le_mul (r₁ ω u) ?_ (norm_nonneg 4 _) e₁)
        refine (rowOne_phase (H.observed ω) I u).trans (add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (s₂ ω)) hL) le_rfl)
      linarith
  simp only [zero_mul, add_zero, one_mul] at h
  refine h.trans ?_
  change _ + ε₁ * L * G₂ + ε₁ * E₁ + ε₁ * (L * κ₂) ≤ _
  have t₁ := mul_nonneg hl hG₃
  have t₂ := mul_nonneg hl hE₂
  have t₃ := mul_nonneg hL hG₃
  have t₄ := mul_nonneg hL hE₂
  have q₁ : 0 ≤ ε₁ * (G₂ + κ₂ + E₁) := by positivity
  have t₅ := mul_nonneg hl q₁
  have t₆ := mul_nonneg hL (mul_nonneg e₁ hE₁)
  have t₇ := mul_nonneg ha (show 0 ≤ √l * E₂ + L * (G₃ + E₂) + G₃ + (√l + L + 1) *
    (ε₁ * (G₂ + κ₂ + E₁)) by positivity)
  have t₈ : 0 ≤ ε₁ * G₂ := by positivity
  have t₉ : 0 ≤ ε₁ * κ₂ := by positivity
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
