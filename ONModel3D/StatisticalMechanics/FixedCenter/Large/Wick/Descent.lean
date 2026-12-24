module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Step
import Mathlib.Tactic

/-! Descent along a decomposition of the cross weight into nonnegative rank-one
parts, dimer-hit/color-wick.md, lines 214–310. The stochastic integral of the
manuscript is replaced by a finite sequence of sign steps, so no choice of a
measurable control is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Finset
open scoped ComplexConjugate

variable {ι : Type*}

/-- The sum of the rank-one matrices of a list of vectors. -/
def blend : List (ι → ℝ) → ι → ι → ℝ
  | [] => fun _ _ => 0
  | y :: L => fun s t => blend L s t + y s * y t

theorem blend_comm (L : List (ι → ℝ)) (s t : ι) : blend L s t = blend L t s := by
  induction L with
  | nil => rfl
  | cons y L ih => simp only [blend, ih, mul_comm (y s)]

theorem blend_nonneg {L : List (ι → ℝ)} (hL : ∀ y ∈ L, ∀ s, 0 ≤ y s) (s t : ι) :
    0 ≤ blend L s t := by
  induction L with
  | nil => exact le_rfl
  | cons y L ih =>
    exact add_nonneg (ih fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (mul_nonneg (hL y List.mem_cons_self s) (hL y List.mem_cons_self t))

/-- The real and imaginary parts of a vertex weight. -/
def part (β : ι → ℂ) : ι ⊕ ι → ℝ := Sum.elim (fun s => (β s).re) fun s => (β s).im

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem norm_mirror_le (β : ι → ℂ) (s : ι ⊕ ι) : ‖mirror β s‖ ≤ ∑ j, |part β j| := by
  have h (s : ι) : ‖β s‖ ≤ ∑ j, |part β j| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Fintype.sum_sum_type]
    exact add_le_add
      (single_le_sum (f := fun s => |(β s).re|) (fun _ _ => abs_nonneg _) (mem_univ s))
      (single_le_sum (f := fun s => |(β s).im|) (fun _ _ => abs_nonneg _) (mem_univ s))
  rcases s with s | s
  · simpa [mirror] using h s
  · exact h s

/-- A common bound for all forms of one state. -/
theorem norm_form_le {β : ι → ℂ} {Q : ι → ι → ℂ} {R : ι → ι → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hQ : ∀ s t, ‖Q s t‖ ≤ K) (hR : ∀ s t, |R s t| ≤ K) (T : Finset (ι ⊕ ι)) :
    ‖form β Q R T‖ ≤ (1 + Fintype.card (ι ⊕ ι) * K + ∑ j, |part β j|) ^ Fintype.card (ι ⊕ ι) := by
  have hs : 0 ≤ ∑ j, |part β j| := by positivity
  have hN : 0 ≤ Fintype.card (ι ⊕ ι) * K := by positivity
  have hB : ∀ s t, ‖bridge Q R s t‖ ≤ K := by
    intro s t
    rcases s with s | s <;> rcases t with t | t <;> simp only [bridge]
    · rw [Complex.norm_conj]; exact hQ s t
    · rw [Complex.norm_real]; exact hR s t
    · rw [Complex.norm_real]; exact hR s t
    · exact hQ s t
  refine (norm_matching_le (N := Fintype.card (ι ⊕ ι))
    (D := 1 + Fintype.card (ι ⊕ ι) * K + ∑ j, |part β j|) hK (norm_mirror_le β) hB (by linarith) (by linarith) T (card_le_univ T)).trans ?_
  exact pow_le_pow_right₀ (by linarith) (card_le_univ T)

/-- The estimate for all lists from the estimate without cross weight. -/
theorem exists_descent (Λ ρ : (Finset (ι ⊕ ι) → ℂ) →ₗ[ℝ] ℝ) {c K A : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hΛ : ∀ p B, (∀ T, ‖p T‖ ≤ B) → |Λ p| ≤ c * B)
    (hρ : ∀ p B, (∀ T, ‖p T‖ ≤ B) → |ρ p| ≤ c * B) (i j : ι) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (M : ι → ι → ℝ), (∀ s t, M s t ≤ K) → ∀ (E : ℝ), 0 ≤ E →
      (∀ (β : ι → ℂ) (Q : ι → ι → ℂ), (∀ s t, Q s t = Q t s) → (∀ s t, ‖Q s t‖ ≤ M s t) →
        β i = β j → (∀ t, Q i t = Q j t) → Λ (form β Q (blend [])) ≤
          A * ρ (form β Q (blend [])) ^ 2 + E * gauge (part β)) →
      ∀ (Y : ℝ), 0 ≤ Y → Y ≤ 1 → ∀ (L : List (ι → ℝ)), (∀ y ∈ L, ∀ s, 0 ≤ y s) →
        (∀ y ∈ L, ∀ s, y s ≤ Y) → (∀ y ∈ L, y i = y j) →
        ∀ (β : ι → ℂ) (Q : ι → ι → ℂ), (∀ s t, Q s t = Q t s) →
          (∀ s t, ‖Q s t‖ + blend L s t ≤ M s t) → β i = β j → (∀ t, Q i t = Q j t) →
          Λ (form β Q (blend L)) ≤ A * ρ (form β Q (blend L)) ^ 2 +
            Real.exp (L.length * ((Fintype.card (ι ⊕ ι) * Y) ^ 2 / 2)) *
              (E + L.length * (d * Y ^ 3)) * gauge (part β) := by
  set N := Fintype.card (ι ⊕ ι) with hN
  obtain ⟨c₁, hc₁, hexp⟩ := norm_expansion_le (κ := ι ⊕ ι) N
  obtain ⟨c₂, hc₂, hpow⟩ := size_pow_le_gauge (κ := ι ⊕ ι) (1 + N * K) (by positivity) (N * 2)
  let r := c * c₁
  have hr : 0 ≤ r := by positivity
  let d := (A * (2 * c * r + r ^ 2) + r) * c₂
  have hd : 0 ≤ d := by positivity
  refine ⟨d, hd, ?_⟩
  intro M hM E hE hend Y hY hY1 L
  set h := ((N : ℝ) * Y) ^ 2 / 2 with hh
  have hh0 : 0 ≤ h := by positivity
  induction L with
  | nil =>
    intro _ _ _ β Q hQ hQM hβ hQt
    refine (hend β Q hQ (fun s t => by simpa [blend] using hQM s t) hβ hQt).trans (le_of_eq ?_)
    simp
  | cons y L ih =>
    intro hL0 hLY hLt β Q hQ hQM hβ hQt
    have hL0' : ∀ z ∈ L, ∀ s, 0 ≤ z s := fun z hz => hL0 z (List.mem_cons_of_mem _ hz)
    have hy0 := hL0 y List.mem_cons_self
    have hyY := hLY y List.mem_cons_self
    have hyt := hLt y List.mem_cons_self
    let p := form β Q (blend (y :: L))
    let B := (1 + N * K + ∑ j, |part β j|) ^ N
    let W := gauge (part β)
    have hW : 0 ≤ W := gauge_nonneg _
    have hS0 : 0 ≤ ∑ j, |part β j| := by positivity
    have hB1 : 1 ≤ B := one_le_pow₀ (by
      have : 0 ≤ (N : ℝ) * K := by positivity
      linarith)
    have hB2 : B ^ 2 ≤ c₂ * W := by
      simp only [B]
      rw [← pow_mul]
      exact hpow (part β)
    have hBB : B ≤ B ^ 2 := by nlinarith
    have hp : ∀ T, ‖p T‖ ≤ B := norm_form_le hK
      (fun s t => by
        have := hQM s t
        have h1 := blend_nonneg hL0 s t
        linarith [hM s t])
      (fun s t => by
        have := hQM s t
        have h1 := blend_nonneg hL0 s t
        rw [abs_of_nonneg h1]
        linarith [hM s t, norm_nonneg (Q s t)])
    obtain ⟨e, he, hρe⟩ := exists_phase y p ρ
    let x := step e y
    have hx : ∀ s, ‖x s‖ ≤ Y := by
      intro s
      rcases s with s | s <;>
        simp only [x, step, mirror, Sum.elim_inl, Sum.elim_inr, Complex.norm_conj, norm_mul, he,
          one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hy0 s)] <;> exact hyY s
    let q (g : ℝ) := form (fun s => β s + g * (e * y s))
      (fun s t => Q s t - e ^ 2 * (y s * y t)) (blend L)
    let err (g : ℝ) : Finset (ι ⊕ ι) → ℂ := q g - (p + g • tilt x p)
    let δ := r * Y ^ 3 * B
    have hY3 : 0 ≤ Y ^ 3 := by positivity
    have hY31 : Y ^ 3 ≤ 1 := pow_le_one₀ hY hY1
    have hδ : 0 ≤ δ := by positivity
    have herr (g : ℝ) (hg : g = 1 ∨ g = -1) : ∀ T, ‖err g T‖ ≤ c₁ * Y ^ 3 * B := by
      intro T
      have := hexp g hg x p Y B hY hY1 hx hp T (card_le_univ T)
      have hs : q g T = ∑ A ∈ T.powerset, hermite (g : ℂ) A.card * (∏ s ∈ A, x s) * p (T \ A) :=
        form_step hQ (blend_comm L) he g y T
      rw [← hs] at this
      simpa only [err, q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul] using this
    have hΛe (g : ℝ) (hg : g = 1 ∨ g = -1) : |Λ (err g)| ≤ δ :=
      (hΛ _ _ (herr g hg)).trans_eq (by simp only [δ, r]; ring)
    have hρe' (g : ℝ) (hg : g = 1 ∨ g = -1) : |ρ (err g)| ≤ δ :=
      (hρ _ _ (herr g hg)).trans_eq (by simp only [δ, r]; ring)
    have hq (g : ℝ) : q g = p + g • tilt x p + err g := by simp only [err]; abel
    have hρq (g : ℝ) : ρ (q g) = ρ p + ρ (err g) := by
      rw [hq, map_add, map_add, map_smul, hρe, smul_zero, add_zero]
    have hΛq (g : ℝ) : Λ (q g) = Λ p + g * Λ (tilt x p) + Λ (err g) := by
      rw [hq, map_add, map_add, map_smul, smul_eq_mul]
    have hsq (g : ℝ) (hg : g = 1 ∨ g = -1) :
        ρ (q g) ^ 2 ≤ ρ p ^ 2 + (2 * c * r + r ^ 2) * (Y ^ 3 * B ^ 2) := by
      rw [hρq]
      have h1 : |ρ p| ≤ c * B := hρ _ _ hp
      have h2 := hρe' g hg
      have h3 : ρ p * ρ (err g) ≤ c * B * δ := (le_abs_self _).trans
        ((abs_mul _ _).le.trans (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)))
      have h4 : ρ (err g) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h5 : δ ^ 2 ≤ r ^ 2 * (Y ^ 3 * B ^ 2) := by
        have : δ ^ 2 = r ^ 2 * (Y ^ 3 * B ^ 2) * Y ^ 3 := by simp only [δ]; ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) hY31
      have h6 : c * B * δ = c * r * (Y ^ 3 * B ^ 2) := by simp only [δ]; ring
      calc (ρ p + ρ (err g)) ^ 2 = ρ p ^ 2 + 2 * (ρ p * ρ (err g)) + ρ (err g) ^ 2 := by ring
        _ ≤ ρ p ^ 2 + 2 * (c * r * (Y ^ 3 * B ^ 2)) + r ^ 2 * (Y ^ 3 * B ^ 2) := by linarith
        _ = _ := by ring
    let EL := Real.exp (L.length * h) * (E + L.length * (d * Y ^ 3))
    have hEL : 0 ≤ EL := by positivity
    let w (g : ℝ) := gauge (part fun s => β s + g * (e * y s))
    have hih (g : ℝ) : Λ (q g) ≤ A * ρ (q g) ^ 2 + EL * w g := by
      refine ih hL0' (fun z hz => hLY z (List.mem_cons_of_mem _ hz))
        (fun z hz => hLt z (List.mem_cons_of_mem _ hz)) _ _ (fun s t => ?_) (fun s t => ?_) ?_ ?_
      · rw [hQ s t, mul_comm (y s : ℂ)]
      · have h1 : ‖Q s t - e ^ 2 * (y s * y t)‖ ≤ ‖Q s t‖ + y s * y t := by
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_pow, he, one_pow, one_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hy0 s),
            abs_of_nonneg (hy0 t)]
        have h2 := hQM s t
        simp only [blend] at h2
        linarith
      · rw [hβ, hyt]
      · intro t
        rw [hQt, hyt]
    have hw : w 1 + w (-1) ≤ 2 * (Real.exp h * W) := by
      let v : ι ⊕ ι → ℝ := Sum.elim (fun s => e.re * y s) fun s => e.im * y s
      have hv : ∑ j, |v j| ≤ N * Y := by
        refine (sum_le_card_nsmul _ _ Y fun s _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
        rcases s with s | s
        · simp only [v, Sum.elim_inl, abs_mul, abs_of_nonneg (hy0 s)]
          have := (Complex.abs_re_le_norm e).trans he.le
          nlinarith [hy0 s, hyY s]
        · simp only [v, Sum.elim_inr, abs_mul, abs_of_nonneg (hy0 s)]
          have := (Complex.abs_im_le_norm e).trans he.le
          nlinarith [hy0 s, hyY s]
      have h1 : (part fun s => β s + ((1:ℝ):ℂ) * (e * y s)) = fun j => part β j + v j := by
        funext s
        rcases s with s | s <;> simp [part, v]
      have h2 : (part fun s => β s + ((-1:ℝ):ℂ) * (e * y s)) = fun j => part β j - v j := by
        funext s
        rcases s with s | s <;> simp [part, v, sub_eq_add_neg]
      simp only [w, h1, h2]
      exact gauge_step _ _ hv
    have a1 := hih 1
    have a2 := hih (-1)
    have b1 := mul_le_mul_of_nonneg_left (hsq 1 (.inl rfl)) hA
    have b2 := mul_le_mul_of_nonneg_left (hsq (-1) (.inr rfl)) hA
    have c1 := (abs_le.mp (hΛe 1 (.inl rfl))).1
    have c2 := (abs_le.mp (hΛe (-1) (.inr rfl))).1
    have d1 := mul_le_mul_of_nonneg_left hw hEL
    rw [hΛq] at a1 a2
    have f1 : δ ≤ r * (Y ^ 3 * B ^ 2) := by
      have : δ = r * (Y ^ 3 * B) := by simp only [δ]; ring
      rw [this]
      gcongr
    have f2 : Y ^ 3 * B ^ 2 ≤ Y ^ 3 * (c₂ * W) := mul_le_mul_of_nonneg_left hB2 hY3
    have f3 : (A * (2 * c * r + r ^ 2) + r) * (Y ^ 3 * B ^ 2) ≤ d * Y ^ 3 * W := by
      refine (mul_le_mul_of_nonneg_left f2 (by positivity)).trans_eq ?_
      simp only [d]
      ring
    have g1 : Λ p ≤ A * ρ p ^ 2 + (Real.exp h * EL + d * Y ^ 3) * W := by
      have e1 : EL * (w 1 + w (-1)) = EL * w 1 + EL * w (-1) := mul_add _ _ _
      have e2 : EL * (2 * (Real.exp h * W)) = 2 * (Real.exp h * EL * W) := by ring
      have e3 : (Real.exp h * EL + d * Y ^ 3) * W = Real.exp h * EL * W + d * Y ^ 3 * W := by ring
      have e4 : (A * (2 * c * r + r ^ 2) + r) * (Y ^ 3 * B ^ 2) =
        A * ((2 * c * r + r ^ 2) * (Y ^ 3 * B ^ 2)) + r * (Y ^ 3 * B ^ 2) := by ring
      rw [mul_add] at b1 b2
      rw [e1, e2] at d1
      rw [e4] at f3
      rw [e3]
      linarith
    refine g1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hW))
    have e1 : Real.exp (((y :: L).length : ℝ) * h) = Real.exp h * Real.exp (L.length * h) := by
      rw [← Real.exp_add, List.length_cons]
      push_cast
      ring_nf
    have e2 : 1 ≤ Real.exp (((y :: L).length : ℝ) * h) := Real.one_le_exp (by positivity)
    have e3 : ((y :: L).length : ℝ) = L.length + 1 := by simp
    have e4 : d * Y ^ 3 ≤ Real.exp (((y :: L).length : ℝ) * h) * (d * Y ^ 3) :=
      le_mul_of_one_le_left (by positivity) e2
    calc Real.exp h * EL + d * Y ^ 3 ≤ Real.exp (((y :: L).length : ℝ) * h) *
          (E + L.length * (d * Y ^ 3)) + Real.exp (((y :: L).length : ℝ) * h) * (d * Y ^ 3) := by
          refine add_le_add (le_of_eq ?_) e4
          simp only [EL]
          rw [e1]
          ring
      _ = _ := by rw [e3]; ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
