module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Contract
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Descent
import Mathlib.Tactic

/-! One rank-one step for a finite family of readings, dimer-hit/color-wick.md,
lines 81–134. The family shares one vector state, so the linear change of a
single real functional of the whole family can be removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open Finset Function FixedCenter.Large.Wick
open scoped ComplexConjugate

/-- The linear change is real linear in the phase. -/
theorem tilt_step {ι : Type*} [DecidableEq ι] (e : ℂ) (y : ι → ℝ) (p : Finset (ι ⊕ ι) → ℂ) :
    tilt (step e y) p = e.re • tilt (step 1 y) p + e.im • tilt (step Complex.I y) p := by
  funext S
  simp only [tilt, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h : step e y s = e.re * step 1 y s + e.im * step Complex.I y s := by
    have he := Complex.re_add_im e
    have hc : conj e = e.re - e.im * Complex.I := by
      apply Complex.ext <;> simp
    rcases s with s | s
    · simp only [step, mirror, Sum.elim_inl, map_mul, Complex.conj_ofReal, map_one,
        Complex.conj_I, hc]
      ring
    · simp only [step, mirror, Sum.elim_inr]
      linear_combination -(y s : ℂ) * he
  rw [h]
  ring

/-- The linear change is linear in the direction. -/
theorem tilt_linear {ι : Type*} [DecidableEq ι] (c d : ℝ) (y z : ι → ℝ) (p : Finset (ι ⊕ ι) → ℂ) :
    tilt (step 1 fun s => c * y s + d * z s) p = c • tilt (step 1 y) p + d • tilt (step 1 z) p := by
  funext S
  simp only [tilt, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h : step 1 (fun s => c * y s + d * z s) s = c * step 1 y s + d * step 1 z s := by
    rcases s with s | s <;> simp [step, mirror]
  rw [h]
  ring

/-- Two real numbers have a unit vector orthogonal to them. -/
theorem exists_rotation (a b : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * a + s * b = 0 := by
  by_cases h : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, by norm_num, by simp [ha, hb]⟩
  · have hp : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hs := Real.sq_sqrt hp.le
    have hn : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    refine ⟨b / √(a ^ 2 + b ^ 2), -a / √(a ^ 2 + b ^ 2), ?_, ?_⟩
    · rw [div_pow, div_pow, hs]
      field_simp
      ring
    · field_simp
      ring

variable {τ κ Ω : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ]

/-- Real vectors as complex vectors. -/
def lifted (ζ : τ → κ → ℝ) : τ → κ → ℂ := fun a k => ζ a k

/-- A real vector weight read in the vectors `ζ`. -/
def read (ζ : τ → κ → ℝ) (v : τ → κ → ℝ) (a : τ) : ℝ := ∑ k, ζ a k * v a k

/-- The forms of a vector state with the cross weight `R`, one for each reading. -/
def state (ζ : Ω → τ → κ → ℝ) (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (R : Ω → τ → τ → ℝ)
    (σ : Ω) : Finset (τ ⊕ τ) → ℂ :=
  form (pull (lifted (ζ σ)) β) (fun a b => R σ a b + lift (lifted (ζ σ)) D a b) (R σ)

/-- The coordinates of a vector state. -/
def coordinate (β : τ → κ → ℂ) : (τ × κ) ⊕ (τ × κ) → ℝ := part (uncurry β)

variable {ζ : Ω → τ → κ → ℝ} {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} {R R' : Ω → τ → τ → ℝ}

omit [DecidableEq τ] in
theorem norm_pull_le {η : τ → κ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hη : ∀ a k, ‖η a k‖ ≤ C) (a : τ) :
    ‖pull η β a‖ ≤ C * ∑ s, |coordinate β s| := by
  have h (s : τ × κ) : ‖uncurry β s‖ ≤ |(uncurry β s).re| + |(uncurry β s).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have h1 : ∑ k, ‖β a k‖ ≤ ∑ s, |coordinate β s| := by
    calc ∑ k, ‖β a k‖ ≤ ∑ b, ∑ k, ‖β b k‖ :=
          single_le_sum (f := fun b => ∑ k, ‖β b k‖)
            (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ a)
      _ = ∑ s : τ × κ, ‖uncurry β s‖ := (Fintype.sum_prod_type fun s : τ × κ => ‖uncurry β s‖).symm
      _ ≤ ∑ s, |coordinate β s| := by
          rw [Fintype.sum_sum_type, ← sum_add_distrib]
          exact sum_le_sum fun s _ => h s
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans
    ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h1 hC)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hη a k) (norm_nonneg _)

omit [Fintype τ] [DecidableEq τ] in
theorem norm_lift_le {η : τ → κ → ℂ} {C K : ℝ} (hC : 0 ≤ C) (hη : ∀ a k, ‖η a k‖ ≤ C) {a b : τ}
    (hD : ∀ k l, ‖D a b k l‖ ≤ K) : ‖lift η D a b‖ ≤ (Fintype.card κ * C) ^ 2 * K := by
  have h : ∀ k l, ‖η a k * η b l * D a b k l‖ ≤ C ^ 2 * K := fun k l => by
    rw [norm_mul, norm_mul, sq]
    exact mul_le_mul (mul_le_mul (hη a k) (hη b l) (norm_nonneg _) hC) (hD k l) (norm_nonneg _)
      (by positivity)
  refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le _ fun l _ => h k l).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring

theorem norm_state_le {K : ℝ} (hK : 0 ≤ K) (hζ : ∀ σ a k, |ζ σ a k| ≤ 1)
    (hQ : ∀ σ a b, ‖(R σ a b : ℂ) + lift (lifted (ζ σ)) D a b‖ ≤ K) (hR : ∀ σ a b, |R σ a b| ≤ K)
    (σ : Ω) (T : Finset (τ ⊕ τ)) : ‖state ζ β D R σ T‖ ≤
      (1 + Fintype.card (τ ⊕ τ) * K + ∑ s, |coordinate β s|) ^ Fintype.card (τ ⊕ τ) := by
  have hs : 0 ≤ ∑ s, |coordinate β s| := by positivity
  have hN : 0 ≤ Fintype.card (τ ⊕ τ) * K := by positivity
  have hb (a : τ) : ‖pull (lifted (ζ σ)) β a‖ ≤ ∑ s, |coordinate β s| := by
    have := norm_pull_le (β := β) (η := lifted (ζ σ)) zero_le_one (fun a k => by
      rw [lifted, Complex.norm_real]
      exact hζ σ a k) a
    rwa [one_mul] at this
  refine (norm_matching_le (N := Fintype.card (τ ⊕ τ)) (B := ∑ s, |coordinate β s|)
    (D := 1 + Fintype.card (τ ⊕ τ) * K + ∑ s, |coordinate β s|) hK (fun s => ?_) (fun s t => ?_)
      (by linarith) (by linarith) T (card_le_univ T)).trans
        (pow_le_pow_right₀ (by linarith) (card_le_univ T))
  · rcases s with s | s
    · simpa [mirror] using hb s
    · exact hb s
  · rcases s with s | s <;> rcases t with t | t <;> simp only [bridge]
    · rw [Complex.norm_conj]
      exact hQ σ s t
    · rw [Complex.norm_real]
      exact hR σ s t
    · rw [Complex.norm_real]
      exact hR σ s t
    · exact hQ σ s t

variable [DecidableEq κ]

/-- One step with a phase for which the functional `ρ` has no linear change. -/
theorem exists_step (Λ ρ : (Ω → Finset (τ ⊕ τ) → ℂ) →ₗ[ℝ] ℝ) {c K A : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hΛ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |Λ p| ≤ c * B)
    (hρ : ∀ p B, (∀ σ T, ‖p σ T‖ ≤ B) → |ρ p| ≤ c * B) (hζ : ∀ σ a k, |ζ σ a k| ≤ 1) [Nonempty Ω] :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ (β : τ → κ → ℂ) (D : τ → τ → κ → κ → ℂ) (R R' : Ω → τ → τ → ℝ)
      (v : τ → κ → ℝ) (e : ℂ) (Y E : ℝ), (∀ a b k l, D a b k l = D b a l k) →
      (∀ σ a b, R' σ a b = R' σ b a) →
      (∀ σ a b, R σ a b = R' σ a b + read (ζ σ) v a * read (ζ σ) v b) →
      (∀ σ a b, ‖(R σ a b : ℂ) + lift (lifted (ζ σ)) D a b‖ ≤ K) → (∀ σ a b, |R σ a b| ≤ K) →
      0 ≤ Y → Y ≤ 1 → (∀ a k, |v a k| ≤ Y) → (∀ σ a, |read (ζ σ) v a| ≤ Y) → ‖e‖ = 1 → 0 ≤ E →
      ρ (fun σ => tilt (step e (read (ζ σ) v)) (state ζ β D R σ)) = 0 →
      (∀ g : ℝ, g = 1 ∨ g = -1 →
        let β' : τ → κ → ℂ := fun a k => β a k + g * (e * v a k)
        let D' : τ → τ → κ → κ → ℂ := fun a b k l => D a b k l + (1 - e ^ 2) * (v a k * v b l)
        Λ (state ζ β' D' R') ≤ A * ρ (state ζ β' D' R') ^ 2 + E * FixedCenter.Large.Wick.gauge (coordinate β')) →
      Λ (state ζ β D R) ≤ A * ρ (state ζ β D R) ^ 2 +
        (Real.exp ((Fintype.card ((τ × κ) ⊕ (τ × κ)) * Y) ^ 2 / 2) * E + d * Y ^ 3) *
          FixedCenter.Large.Wick.gauge (coordinate β) := by
  set N := Fintype.card (τ ⊕ τ) with hN
  obtain ⟨c₁, hc₁, hexp⟩ := norm_expansion_le (κ := τ ⊕ τ) N
  obtain ⟨c₂, hc₂, hpow⟩ := size_pow_le_gauge (κ := (τ × κ) ⊕ (τ × κ)) (1 + N * K) (by positivity)
    (N * 2)
  let r := c * c₁
  have hr : 0 ≤ r := by positivity
  let d := (A * (2 * c * r + r ^ 2) + r) * c₂
  refine ⟨d, by positivity, ?_⟩
  intro β D R R' v e Y E hD hR' hRR hQK hRK hY hY1 hv hx he hE hzero hih
  let p := state ζ β D R
  let B := (1 + N * K + ∑ s, |coordinate β s|) ^ N
  let W := FixedCenter.Large.Wick.gauge (coordinate β)
  have hW : 0 ≤ W := gauge_nonneg _
  have hS0 : 0 ≤ ∑ s, |coordinate β s| := by positivity
  have hB1 : 1 ≤ B := one_le_pow₀ (by
    have : 0 ≤ (N : ℝ) * K := by positivity
    linarith)
  have hB2 : B ^ 2 ≤ c₂ * W := by
    simp only [B]
    rw [← pow_mul]
    exact hpow _
  have hBB : B ≤ B ^ 2 := by nlinarith
  have hp : ∀ σ T, ‖p σ T‖ ≤ B := norm_state_le hK hζ hQK hRK
  let β' (g : ℝ) : τ → κ → ℂ := fun a k => β a k + g * (e * v a k)
  let D' : τ → τ → κ → κ → ℂ := fun a b k l => D a b k l + (1 - e ^ 2) * (v a k * v b l)
  let q (g : ℝ) := state ζ (β' g) D' R'
  let t : Ω → Finset (τ ⊕ τ) → ℂ := fun σ => tilt (step e (read (ζ σ) v)) (p σ)
  let err (g : ℝ) : Ω → Finset (τ ⊕ τ) → ℂ := q g - (p + g • t)
  have hread (σ : Ω) (a : τ) : ((read (ζ σ) v a : ℝ) : ℂ) = ∑ k, lifted (ζ σ) a k * v a k := by
    simp [read, lifted]
  have hqe (g : ℝ) (σ : Ω) (T : Finset (τ ⊕ τ)) : q g σ T =
      ∑ A ∈ T.powerset, hermite (g : ℂ) A.card * (∏ s ∈ A, step e (read (ζ σ) v) s) * p σ (T \ A) := by
    have hRe : R σ = fun a b => R' σ a b + read (ζ σ) v a * read (ζ σ) v b := by
      funext a b
      exact hRR σ a b
    have h := form_step (β := pull (lifted (ζ σ)) β)
      (Q := fun a b => (R σ a b : ℂ) + lift (lifted (ζ σ)) D a b) (R := R' σ)
      (fun a b => by
        have h1 : R σ a b = R σ b a := by rw [hRR, hRR, hR' σ a b]; ring
        rw [h1, lift_comm hD]) (hR' σ) he g (read (ζ σ) v) T
    simp only [p, state]
    rw [hRe] at h ⊢
    rw [← h]
    simp only [q, state]
    congr 1
    · funext a
      simp only [pull, β', mul_add, sum_add_distrib, hread, mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by ring
    · funext a b
      have e1 : lift (lifted (ζ σ)) D' a b = lift (lifted (ζ σ)) D a b +
          (1 - e ^ 2) * ((read (ζ σ) v a : ℂ) * read (ζ σ) v b) := by
        rw [hread, hread, sum_mul_sum, mul_sum]
        simp only [lift, D', mul_add, sum_add_distrib, mul_sum]
        congr 1
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      rw [e1]
      push_cast
      ring
  let δ := r * Y ^ 3 * B
  have hY3 : 0 ≤ Y ^ 3 := by positivity
  have hY31 : Y ^ 3 ≤ 1 := pow_le_one₀ hY hY1
  have hδ : 0 ≤ δ := by positivity
  have hstep (σ : Ω) : ∀ s, ‖step e (read (ζ σ) v) s‖ ≤ Y := by
    intro s
    rcases s with s | s <;>
      simp only [step, mirror, Sum.elim_inl, Sum.elim_inr, Complex.norm_conj, norm_mul, he,
        one_mul, Complex.norm_real, Real.norm_eq_abs] <;> exact hx σ s
  have herr (g : ℝ) (hg : g = 1 ∨ g = -1) : ∀ σ T, ‖err g σ T‖ ≤ c₁ * Y ^ 3 * B := by
    intro σ T
    have := hexp g hg (step e (read (ζ σ) v)) (p σ) Y B hY hY1 (hstep σ) (hp σ) T (card_le_univ T)
    rw [← hqe] at this
    simpa only [err, t, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul] using this
  have hΛe (g : ℝ) (hg : g = 1 ∨ g = -1) : |Λ (err g)| ≤ δ :=
    (hΛ _ _ (herr g hg)).trans_eq (by simp only [δ, r]; ring)
  have hρe (g : ℝ) (hg : g = 1 ∨ g = -1) : |ρ (err g)| ≤ δ :=
    (hρ _ _ (herr g hg)).trans_eq (by simp only [δ, r]; ring)
  have hq (g : ℝ) : q g = p + g • t + err g := by simp only [err]; abel
  have hρt : ρ t = 0 := hzero
  have hρq (g : ℝ) : ρ (q g) = ρ p + ρ (err g) := by
    rw [hq, map_add, map_add, map_smul, hρt, smul_zero, add_zero]
  have hΛq (g : ℝ) : Λ (q g) = Λ p + g * Λ t + Λ (err g) := by
    rw [hq, map_add, map_add, map_smul, smul_eq_mul]
  have hsq (g : ℝ) (hg : g = 1 ∨ g = -1) :
      ρ (q g) ^ 2 ≤ ρ p ^ 2 + (2 * c * r + r ^ 2) * (Y ^ 3 * B ^ 2) := by
    rw [hρq]
    have h1 : |ρ p| ≤ c * B := hρ _ _ hp
    have h2 := hρe g hg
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
  set H := (Fintype.card ((τ × κ) ⊕ (τ × κ)) : ℝ) * Y with hH
  let w (g : ℝ) := FixedCenter.Large.Wick.gauge (coordinate (β' g))
  have hw : w 1 + w (-1) ≤ 2 * (Real.exp (H ^ 2 / 2) * W) := by
    let z : (τ × κ) ⊕ (τ × κ) → ℝ := Sum.elim (fun s => e.re * v s.1 s.2) fun s => e.im * v s.1 s.2
    have hz : ∑ s, |z s| ≤ H := by
      refine (sum_le_card_nsmul _ _ Y fun s _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
      rcases s with s | s
      · simp only [z, Sum.elim_inl, abs_mul]
        exact (mul_le_mul ((Complex.abs_re_le_norm e).trans he.le) (hv s.1 s.2) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul Y)
      · simp only [z, Sum.elim_inr, abs_mul]
        exact (mul_le_mul ((Complex.abs_im_le_norm e).trans he.le) (hv s.1 s.2) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul Y)
    have h1 : coordinate (β' 1) = fun s => coordinate β s + z s := by
      funext s
      rcases s with s | s <;> simp [coordinate, part, z, β', uncurry]
    have h2 : coordinate (β' (-1)) = fun s => coordinate β s - z s := by
      funext s
      rcases s with s | s <;> simp [coordinate, part, z, β', uncurry, sub_eq_add_neg]
    simp only [w, h1, h2]
    exact gauge_step _ _ hz
  have a1 : Λ (q 1) ≤ A * ρ (q 1) ^ 2 + E * w 1 := hih 1 (.inl rfl)
  have a2 : Λ (q (-1)) ≤ A * ρ (q (-1)) ^ 2 + E * w (-1) := hih (-1) (.inr rfl)
  have b1 := mul_le_mul_of_nonneg_left (hsq 1 (.inl rfl)) hA
  have b2 := mul_le_mul_of_nonneg_left (hsq (-1) (.inr rfl)) hA
  have c1 := (abs_le.mp (hΛe 1 (.inl rfl))).1
  have c2 := (abs_le.mp (hΛe (-1) (.inr rfl))).1
  have d1 := mul_le_mul_of_nonneg_left hw hE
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
  change Λ p ≤ A * ρ p ^ 2 + (Real.exp (H ^ 2 / 2) * E + d * Y ^ 3) * W
  have e1 : E * (w 1 + w (-1)) = E * w 1 + E * w (-1) := mul_add _ _ _
  have e2 : E * (2 * (Real.exp (H ^ 2 / 2) * W)) = 2 * (Real.exp (H ^ 2 / 2) * E * W) := by ring
  have e3 : (Real.exp (H ^ 2 / 2) * E + d * Y ^ 3) * W =
    Real.exp (H ^ 2 / 2) * E * W + d * Y ^ 3 * W := by ring
  have e4 : (A * (2 * c * r + r ^ 2) + r) * (Y ^ 3 * B ^ 2) =
    A * ((2 * c * r + r ^ 2) * (Y ^ 3 * B ^ 2)) + r * (Y ^ 3 * B ^ 2) := by ring
  rw [mul_add] at b1 b2
  rw [e1, e2] at d1
  rw [e4] at f3
  rw [e3]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
