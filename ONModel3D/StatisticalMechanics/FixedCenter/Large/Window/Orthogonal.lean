module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Moment

/-! Scores at different sites are orthogonal under independent sites, so their
sum over a window grows like the square root of its size,
uniform-phase-diagram/center/smooth.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window

open MeasureTheory LeeYang LayerBridge.Capacity

variable {I : Type*} [DecidableEq I] {N : ℕ+} {i j a : Fin N} {t : I} {k : I → Fin N → ℝ}
  {ε B : ℝ} {F : (I → Spin N) → ℝ}

theorem lift_of_eq (h : ∀ σ τ : I → Spin N, (∀ s, s ≠ t → σ s = τ s) → F σ = F τ) :
    Lift i j a t F (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun _ => continuous_const, fun c _ z σ => ?_, fun σ => by simp⟩
  have he (x : ℝ) : F (turn c a (Pi.single t 1) x σ) = F σ := by
    refine h _ _ fun s hs => Subtype.ext ?_
    rw [turn_apply, Pi.single_eq_of_ne hs, mul_zero,
      PhaseDiagram.Infrared.Generator.rotation_zero_apply]
  simp only [he]
  exact hasDerivAt_const z _

omit [DecidableEq I] in
theorem score_local (ε : ℝ) (i j a : Fin N) (k : I → Fin N → ℝ) {σ τ : I → Spin N}
    (h : σ t = τ t) : score ε i j a k t σ = score ε i j a k t τ := by
  simp only [score, first, second, bend, slope, fraction, inverse, outer, radius, h]

/-- The sum of the two scores at one site. -/
def siteScore (ε : ℝ) (i j : Fin N) (k : I → Fin N → ℝ) (t : I) (σ : I → Spin N) : ℝ :=
  score ε i j i k t σ + score ε i j j k t σ

omit [DecidableEq I] in
theorem continuous_siteScore (hij : i ≠ j) (hε : 0 < ε) (k : I → Fin N → ℝ) :
    Continuous (siteScore ε i j k t) :=
  (continuous_score hij hε k).add (continuous_score hij hε k)

variable [Fintype I]

theorem mean_score_zero (hij : i ≠ j) (ha : a = i ∨ a = j) (hε : 0 < ε) (hF : Continuous F)
    (h : ∀ σ τ : I → Spin N, (∀ s, s ≠ t → σ s = τ s) → F σ = F τ) :
    mean (potential k) (fun σ => F σ * score ε i j a k t σ) = 0 := by
  have h0 : Lift i j a t F (fun σ => radius i j t σ * (fun _ => (0:ℝ)) σ) :=
    (lift_of_eq h).congr fun σ => (mul_zero _).symm
  have h1 : Lift i j a t (fun _ : I → Spin N => (0:ℝ))
      (fun σ => radius i j t σ * (fun _ => (0:ℝ)) σ) :=
    (Lift.const 0).congr fun σ => (mul_zero _).symm
  rw [← mean_score hij ha hε hF continuous_const continuous_const h0 h1]
  simp only [mul_zero]
  exact mean_const (continuous_potential k) 0

theorem mean_site_zero (hij : i ≠ j) (hε : 0 < ε) {s : I} (hs : s ≠ t) :
    mean (potential k) (fun σ => siteScore ε i j k s σ * siteScore ε i j k t σ) = 0 := by
  have hc := continuous_siteScore (t := s) hij hε k
  have hl (σ τ : I → Spin N) (h : ∀ r, r ≠ t → σ r = τ r) :
      siteScore ε i j k s σ = siteScore ε i j k s τ := by
    unfold siteScore
    rw [score_local ε i j i k (h s hs), score_local ε i j j k (h s hs)]
  have h := mean_add (potential k)
    (F := fun σ => siteScore ε i j k s σ * score ε i j i k t σ)
    (G := fun σ => siteScore ε i j k s σ * score ε i j j k t σ)
    (hc.mul (continuous_score hij hε k)) (hc.mul (continuous_score hij hε k))
    (continuous_potential k)
  rw [mean_score_zero hij (Or.inl rfl) hε hc hl, mean_score_zero hij (Or.inr rfl) hε hc hl,
    add_zero] at h
  simpa only [siteScore, mul_add] using h

def siteBound (N : ℕ+) (B : ℝ) : ℝ := 2 * scoreBound N B * ((N : ℕ) + B^2)^2

theorem mean_site_sq_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hε : 0 < ε) (hB : 0 ≤ B)
    (hk : ∑ c, k t c ^ 2 ≤ B^2) :
    mean (potential k) (fun σ => siteScore ε i j k t σ ^ 2) ≤ siteBound N B ^ 2 := by
  have hv := continuous_inverse (I := I) (t := t) hij hε
  have hle (σ : I → Spin N) : siteScore ε i j k t σ ^ 2 ≤
      (2 * scoreBound N B)^2 * inverse ε i j t σ ^ 4 := by
    have h1 := abs_score_le (a := i) hij hε hB hk σ
    have h2 := abs_score_le (a := j) hij hε hB hk σ
    have h3 : |siteScore ε i j k t σ| ≤ 2 * scoreBound N B * inverse ε i j t σ ^ 2 :=
      (abs_add_le _ _).trans (by linarith only [h1, h2])
    calc siteScore ε i j k t σ ^ 2 = |siteScore ε i j k t σ| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * scoreBound N B * inverse ε i j t σ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = _ := by ring
  refine (mean_mono (G := fun σ => (2 * scoreBound N B)^2 * inverse ε i j t σ ^ 4)
    (continuous_potential k) ((continuous_siteScore hij hε k).pow 2)
    (continuous_const.mul (hv.pow 4)) hle).trans ?_
  rw [mean_const_mul]
  refine (mul_le_mul_of_nonneg_left (moment_le hN hij hε hk le_rfl) (sq_nonneg _)).trans_eq ?_
  unfold siteBound
  ring

theorem mean_sum_sq_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hε : 0 < ε) (hB : 0 ≤ B)
    (hk : ∀ t, ∑ c, k t c ^ 2 ≤ B^2) :
    mean (potential k) (fun σ => (∑ t, siteScore ε i j k t σ) ^ 2) ≤
      Fintype.card I * siteBound N B ^ 2 := by
  have hc (t : I) := continuous_siteScore (t := t) hij hε k
  have hs (S : Finset I) : mean (potential k) (fun σ => (∑ t ∈ S, siteScore ε i j k t σ) ^ 2) ≤
      S.card * siteBound N B ^ 2 := by
    induction S using Finset.induction_on with
    | empty => simp [mean_const (continuous_potential k)]
    | insert t S ht ih =>
      have hS : Continuous fun σ => ∑ s ∈ S, siteScore ε i j k s σ :=
        continuous_finsetSum _ fun s _ => hc s
      have h0 : mean (potential k) (fun σ => (∑ s ∈ S, siteScore ε i j k s σ) *
          siteScore ε i j k t σ) = 0 := by
        have h1 (R : Finset I) (hR : t ∉ R) : mean (potential k)
            (fun σ => (∑ s ∈ R, siteScore ε i j k s σ) * siteScore ε i j k t σ) = 0 := by
          induction R using Finset.induction_on with
          | empty => simp [mean_const (continuous_potential k)]
          | insert s R hs ih' =>
            simp only [Finset.mem_insert, not_or] at hR
            have h2 := mean_add (potential k)
              (F := fun σ => siteScore ε i j k s σ * siteScore ε i j k t σ)
              (G := fun σ => (∑ r ∈ R, siteScore ε i j k r σ) * siteScore ε i j k t σ)
              ((hc s).mul (hc t)) ((continuous_finsetSum _ fun r _ => hc r).mul (hc t))
              (continuous_potential k)
            rw [mean_site_zero hij hε (Ne.symm hR.1), ih' hR.2, add_zero] at h2
            simpa only [Finset.sum_insert hs, add_mul] using h2
        exact h1 S ht
      have h3 := mean_add (potential k) (F := fun σ => siteScore ε i j k t σ ^ 2)
        (G := fun σ => (∑ s ∈ S, siteScore ε i j k s σ) ^ 2) ((hc t).pow 2) (hS.pow 2)
        (continuous_potential k)
      have h4 := mean_add (potential k) (F := fun σ => siteScore ε i j k t σ ^ 2 +
        (∑ s ∈ S, siteScore ε i j k s σ) ^ 2)
        (G := fun σ => 2 * ((∑ s ∈ S, siteScore ε i j k s σ) * siteScore ε i j k t σ))
        (((hc t).pow 2).add (hS.pow 2)) (continuous_const.mul (hS.mul (hc t)))
        (continuous_potential k)
      rw [mean_const_mul, h0, mul_zero, add_zero, h3] at h4
      have h5 : (fun σ => (∑ s ∈ insert t S, siteScore ε i j k s σ) ^ 2) = fun σ =>
          siteScore ε i j k t σ ^ 2 + (∑ s ∈ S, siteScore ε i j k s σ) ^ 2 +
            2 * ((∑ s ∈ S, siteScore ε i j k s σ) * siteScore ε i j k t σ) := by
        funext σ
        rw [Finset.sum_insert ht]
        ring
      rw [h5, h4, Finset.card_insert_of_notMem ht, Nat.cast_succ]
      linarith only [ih, mean_site_sq_le hN hij hε hB (hk t)]
  exact hs Finset.univ

/-- A bounded reading paired with the sum of all scores. -/
theorem abs_mean_mul_sum_le (hN : 12 ≤ N.val) (hij : i ≠ j) (hε : 0 < ε) (hB : 0 ≤ B)
    (hk : ∀ t, ∑ c, k t c ^ 2 ≤ B^2) (hF : Continuous F) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ σ, |F σ| ≤ A) :
    |mean (potential k) (fun σ => F σ * ∑ t, siteScore ε i j k t σ)| ≤
      A * Real.sqrt (Fintype.card I) * siteBound N B := by
  have hs : Continuous fun σ => ∑ t, siteScore ε i j k t σ :=
    continuous_finsetSum _ fun t _ => continuous_siteScore hij hε k
  have hp := continuous_potential k
  have hb : 0 ≤ siteBound N B := by
    have hN0 : (0:ℝ) ≤ (N : ℕ) := Nat.cast_nonneg _
    unfold siteBound scoreBound
    positivity
  have h1 := sq_mean_le hp (hF.mul hs)
  have h2 : mean (potential k) (fun σ => (F σ * ∑ t, siteScore ε i j k t σ) ^ 2) ≤
      A^2 * (Fintype.card I * siteBound N B ^ 2) := by
    refine (mean_mono hp ((hF.mul hs).pow 2) (continuous_const.mul (hs.pow 2)) fun σ => ?_).trans
      ((mean_const_mul (potential k) (fun σ => (∑ t, siteScore ε i j k t σ) ^ 2) (A^2)).trans_le
        (mul_le_mul_of_nonneg_left (mean_sum_sq_le hN hij hε hB hk) (sq_nonneg A)))
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.mp (hf σ)).1 (abs_le.mp (hf σ)).2)
      (sq_nonneg _)
  refine abs_le_of_sq_le_sq (h1.trans (h2.trans_eq ?_)) (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Window
end
