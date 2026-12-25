module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Order
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Couple
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! The low orders in every moment: the changes of the frozen second and third cumulants, with
one slot restricted, in terms of the start, the replies of the third order and the replies to the
drift. positive/single.md, the section on the second and the third order, slow/triangle.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {K m : ℕ}

/-- A family of paths over a tree, whose replies are known one step ahead. -/
structure Family {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] (T : Schatten.Tree Ω)
    (ε : ℕ → Ω → ℝ) (F : Ω → Flow V K) (c : Fin K → Ω → ℝ) (step : V × Fin m ≃ Fin K)
    (start : V → Fin m → ℕ) (γ : Ω → Fin K → ℝ) (δ₁ : Ω → Fin K → V → ℝ)
    (δ₂ : Ω → Fin K → V → V → ℝ) (l : ℝ) (N : ℕ) : Prop where
  observed : ∀ ω, Observed (F ω) step start (γ ω) (δ₁ ω) (δ₂ ω) l N
  symmetric : ∀ ω, (F ω).Symmetric
  drift : ∀ ω k x y, δ₂ ω k x y = δ₂ ω k y x
  strength : ∀ k ω, (F ω).θ k = ε k ω * c k ω
  known : ∀ k : Fin K, T.Known k.val fun ω =>
    ((c k ω, k.val < (F ω).τ), ((F ω).second k, (F ω).third k))

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V] {T : Schatten.Tree Ω}
  {ε : ℕ → Ω → ℝ} {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K}
  {start : V → Fin m → ℕ} {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ}
  {δ₂ : Ω → Fin K → V → V → ℝ} {l : ℝ} {N : ℕ}

open scoped Classical in
theorem Family.known_two (h : Family T ε F c step start γ δ₁ δ₂ l N) (s : V → ℕ) (k : Fin K) :
    T.Known k.val fun ω => c k ω • coefTwo (F ω) s k := by
  have h1 := (h.known k).comp fun a => a.1.1 • (Matrix.of fun x y =>
    (if k.val < s x ∧ a.1.2 then (1:ℝ) else 0) * (if k.val < s y ∧ a.1.2 then 1 else 0) *
      a.2.1 x y : Matrix V V ℝ)
  refine (congrArg (T.Known k.val) (funext fun ω => Matrix.ext fun x y => ?_)).mp h1
  simp only [Matrix.smul_apply, of_apply, coefTwo, Flow.on]
  by_cases h2 : k.val < s x <;> by_cases h3 : k.val < s y <;> by_cases h4 : k.val < (F ω).τ <;>
    simp [h2, h3, h4]

open scoped Classical in
theorem Family.known_three (h : Family T ε F c step start γ δ₁ δ₂ l N) (s : V → ℕ) (k : Fin K) :
    T.Known k.val fun ω => c k ω • coefThree (F ω) s k := by
  have h1 := (h.known k).comp fun a => a.1.1 • (Matrix.of fun x (p : V × V) =>
    (if k.val < s x ∧ a.1.2 then (1:ℝ) else 0) * ((if k.val < s p.1 ∧ a.1.2 then 1 else 0) *
      (if k.val < s p.2 ∧ a.1.2 then 1 else 0)) * a.2.2 x p.1 p.2 : Matrix V (V × V) ℝ)
  refine (congrArg (T.Known k.val) (funext fun ω => Matrix.ext fun x p => ?_)).mp h1
  simp only [Matrix.smul_apply, of_apply, coefThree, Flow.on]
  by_cases h2 : k.val < s x <;> by_cases h3 : k.val < s p.1 <;> by_cases h5 : k.val < s p.2 <;>
    by_cases h4 : k.val < (F ω).τ <;> simp [h2, h3, h4, h5]

/-- The low orders. When the rows of the first and the second replies are small up to the stopping
time, the changes of the frozen second and third cumulants with one restricted slot have small
moments: the numbers `κ₂`, `κ₃` bound the start, `A` the square function of the third order,
which is the integrated fourth cumulant, and the last two terms are the replies to the drift. -/
theorem low_order (r : ℕ) (hr : 1 ≤ r) {κ : ℝ} (hκ : 0 < κ) (l : ℝ) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
      {T : Schatten.Tree Ω}, T.Regular κ → ∀ {K m N : ℕ} {ε : ℕ → Ω → ℝ}, Row.Noise T K ε →
      ∀ {F : Ω → Flow V K} {c : Fin K → Ω → ℝ} {step : V × Fin m ≃ Fin K} {start : V → Fin m → ℕ}
        {γ : Ω → Fin K → ℝ} {δ₁ : Ω → Fin K → V → ℝ} {δ₂ : Ω → Fin K → V → V → ℝ},
        Family T ε F c step start γ δ₁ δ₂ l N → ∀ (I : V → Prop) {ε₁ ε₃ κ₂ κ₃ A : ℝ},
        0 ≤ ε₁ → ε₁ ≤ ε₀ → 0 ≤ ε₃ → ε₃ ≤ ε₀ → 0 ≤ κ₂ → 0 ≤ κ₃ → 0 ≤ A →
        (∀ ω t, norm 4 ((F ω).rowOne fun x => start x t) ≤ ε₁) →
        (∀ ω t, norm 4 ((F ω).rowTwo fun x => start x t) ≤ ε₃) →
        (∀ ω, norm 4 (keep (fun _ y => I y) (Matrix.of ((F ω).two 0))) ≤ κ₂) →
        (∀ ω, startThree (F ω) I ≤ κ₃) →
        (∀ t, T.moment (4*r) (fun ω => norm 2 (keep (fun p _ => I p.2)
          (rowsThree (F ω) fun x => start x t))) ≤ A) →
        let a₁ := T.moment (4*r) fun ω => errOne (F ω) m (δ₁ ω) l N I
        let a₂ := T.moment (4*r) fun ω => errTwo (F ω) m (δ₂ ω) l N I
        T.moment (4*r) (fun ω => gapThree (F ω) start I) ≤
          C * (A + (ε₁ + ε₃) * (κ₂ + κ₃ + a₁ + a₂)) ∧
        T.moment (4*r) (fun ω => gapTwo (F ω) start I) ≤
          C * (A + κ₃ + a₂ + (ε₁ + ε₃) * (κ₂ + κ₃ + a₁ + a₂)) := by
  obtain ⟨a,ha,h₂⟩ := two_moment r hr hκ
  obtain ⟨d,hd,h₃⟩ := three_moment r hr hκ
  set L := √2 * √l
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg l)
  let C₃ := 4 * d + 2 * (4 * L * (4 * a + 2) * (1 + L) + 8 * (1 + L))
  let C₂ := 4 * a * L * C₃ + 4 * a * (1 + L) + 2 * (1 + L)
  have hC₃ : 0 ≤ C₃ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  let D := 1 + 4 * L + 64 * a * L^2
  have hD : 0 < D := by positivity
  refine ⟨C₂ + C₃, 1/D, by positivity, by positivity, fun {Ω V} _ _ _ {T} hT {K m N ε} hε
    {F c step start γ δ₁ δ₂} H I {ε₁ ε₃ κ₂ κ₃ A} e₁ e₁' e₃ e₃' k₂ k₃ hA r₁ r₂ s₂ s₃ hq => ?_⟩
  intro a₁ a₂
  have hp : (1:ℝ) ≤ 4*r := by
    have : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have ha₁ : 0 ≤ a₁ := T.moment_nonneg _ _
  have ha₂ : 0 ≤ a₂ := T.moment_nonneg _ _
  have b₁ : ε₁ * D ≤ 1 := by rwa [le_div_iff₀ hD] at e₁'
  have b₃ : ε₃ * D ≤ 1 := by rwa [le_div_iff₀ hD] at e₃'
  have c₁ : 0 ≤ ε₁ * L := by positivity
  have c₂ : 0 ≤ ε₁ * (a * L^2) := by positivity
  have c₃ : 0 ≤ ε₃ * L := by positivity
  have hs : L * ε₁ ≤ 1/4 := by simp only [D] at b₁; linarith
  have hs' : 32 * a * L^2 * (ε₁ + ε₃) ≤ 1 := by simp only [D] at b₁ b₃; linarith
  have hε₁ : ε₁ ≤ 1 := by simp only [D] at b₁; linarith
  set G₂ := T.moment (4*r) fun ω => gapTwo (F ω) start I
  set G₃ := T.moment (4*r) fun ω => gapThree (F ω) start I
  have hG₂ : 0 ≤ G₂ := T.moment_nonneg _ _
  have hG₃ : 0 ≤ G₃ := T.moment_nonneg _ _
  have n₂ : T.moment (4*r) (fun ω => root fun u => norm 4 (keep (fun _ y => I y)
      ((F ω).noiseTwo fun x => start x u))) ≤ a * (2 * (L * (G₃ + κ₃) + a₂)) := by
    refine moment_root_le T hr (by positivity) fun u => ?_
    refine (h₂ hT hε (fun x => start x u) (fun _ y => I y) H.strength (H.known_two _)
      fun ω => (H.symmetric ω).second).trans (mul_le_mul_of_nonneg_left ?_ ha)
    have h := moment_four (T := T) hp (X := fun ω => norm 4 (keep (fun _ y => I y)
      (rowsTwo (F ω) fun x => start x u)) + norm 4 (keep (fun p _ => I p.2)
        (rowsTwo (F ω) fun x => start x u))) (Y := fun ω => gapThree (F ω) start I)
      (Z := fun ω => errTwo (F ω) m (δ₂ ω) l N I) (W := fun _ => 0) (U := fun _ => 0)
      (a := 2 * L) (b := 2) (c := 0) (d := 0) (e := 2 * L * κ₃) (by positivity) (by norm_num)
      le_rfl le_rfl (by positivity) (fun ω => add_nonneg (norm_nonneg 4 _) (norm_nonneg 4 _))
      fun ω => by
        have h4 := rowsTwo_phase (H.observed ω) (H.symmetric ω) (H.drift ω) I u
        have h5 := mul_le_mul_of_nonneg_left (s₃ ω) hL
        linarith
    refine h.trans (le_of_eq ?_)
    simp only [G₃, a₂]
    ring
  have n₃ : T.moment (4*r) (fun ω => root fun u => norm 2 (keep (fun x _ => I x)
      ((F ω).noiseThree fun x => start x u))) ≤ d * A :=
    moment_root_le T hr (by positivity) fun u => (h₃ hT hε (fun x => start x u) I H.strength
      (H.known_three _)).trans (mul_le_mul_of_nonneg_left (hq u) hd)
  have H₂ : G₂ ≤ 4 * a * (L * (G₃ + κ₃) + a₂) + 2 * ε₁ * (L * κ₂ + a₁) := by
    have h := moment_four (T := T) hp (X := fun ω => gapTwo (F ω) start I)
      (Y := fun ω => root fun u => norm 4 (keep (fun _ y => I y)
        ((F ω).noiseTwo fun x => start x u))) (Z := fun ω => errOne (F ω) m (δ₁ ω) l N I)
      (W := fun _ => 0) (U := fun _ => 0) (a := 2) (b := 2 * ε₁) (c := 0) (d := 0)
      (e := 2 * ε₁ * (L * κ₂)) (by norm_num) (by positivity) le_rfl le_rfl (by positivity)
      (fun ω => root_nonneg _) fun ω => by
        have h4 := gapTwo_le (H.observed ω) I e₁ (r₁ ω) (hs.trans (by norm_num))
        have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s₂ ω) hL)
          (show 0 ≤ 2 * ε₁ by positivity)
        linarith
    simp only [zero_mul, add_zero] at h
    linarith
  have H₃ : G₃ ≤ 2 * d * A + 2 * ((L * (G₂ + κ₂) + a₁) * (ε₃ + 2 * ε₁^2) +
      2 * ε₁ * (L * κ₃ + a₂)) := by
    have h := moment_four (T := T) hp (X := fun ω => gapThree (F ω) start I)
      (Y := fun ω => root fun u => norm 2 (keep (fun x _ => I x)
        ((F ω).noiseThree fun x => start x u))) (Z := fun ω => gapTwo (F ω) start I)
      (W := fun ω => errOne (F ω) m (δ₁ ω) l N I) (U := fun ω => errTwo (F ω) m (δ₂ ω) l N I)
      (a := 2) (b := 2 * (ε₃ + 2 * ε₁^2) * L) (c := 2 * (ε₃ + 2 * ε₁^2)) (d := 4 * ε₁)
      (e := 2 * (ε₃ + 2 * ε₁^2) * (L * κ₂) + 4 * ε₁ * (L * κ₃)) (by norm_num) (by positivity)
      (by positivity) (by positivity) (by positivity) (fun ω => root_nonneg _) fun ω => by
        have h4 := gapThree_le (H.observed ω) (H.symmetric ω) I e₁ e₃ (r₁ ω) (r₂ ω) hs
        have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s₂ ω) hL)
          (show 0 ≤ 2 * (ε₃ + 2 * ε₁^2) by positivity)
        have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s₃ ω) hL)
          (show 0 ≤ 4 * ε₁ by positivity)
        linarith
    linarith
  have h := coupled hL ha hd hG₃ hA k₂ k₃ ha₁ ha₂ e₁ e₃ hε₁ hs' H₂ H₃
  have hS : 0 ≤ (ε₁ + ε₃) * (κ₂ + κ₃ + a₁ + a₂) := by positivity
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),
    h.2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  · change C₃ ≤ C₂ + C₃; linarith
  · change C₂ ≤ C₂ + C₃; linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
