module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Step.Phase

/-! In the static triple innovation a single report can be made
uniformly small by increasing the number of reports at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m t : ℕ} {F : Flow V K}
  {site : Fin K → V} {γ : Fin K → ℝ} {s : V → ℕ} {start : V → Fin m → ℕ}

theorem slice_le (F : Flow V K) (x : V) :
    norm 2 (Matrix.of fun y z => F.three 0 x y z) ≤ norm 2 (initThree F) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg 2 _) ?_
  rw [norm_two_sq,norm_two_sq]
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun x => ∑ p, (initThree F x p)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ x))
  rw [Fintype.sum_prod_type]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem still_step (i : Fin K) (hi : F.τ = i.val+1) (s : V → ℕ) (x y : V) :
    (F.still γ site).frozenTwo s x y -
      ((F.cut i.val (by omega)).still γ site).frozenTwo s x y =
      if i.val < min (s x) (s y) then F.θ i * γ i * F.three 0 (site i) x y else 0 := by
  let G := F.still γ site
  change G.two (min (min (s x) (s y)) F.τ) x y -
    G.two (min (min (s x) (s y)) i.val) x y = _
  by_cases h : i.val < min (s x) (s y)
  · have hi' : i.val < G.τ := show i.val < F.τ by omega
    rw [hi,min_eq_right h,min_eq_right h.le,ite_eq_left h,G.two_succ i hi',add_sub_cancel_left]
    simp only [G,Flow.still]
    ring
  · rw [min_eq_left (le_of_not_gt h),min_eq_left (show min (s x) (s y) ≤ F.τ by omega),
      sub_self,ite_eq_right h]

theorem still_le (ht : t ≤ F.τ) (ht' : F.τ ≤ t+1) (site : Fin K → V) (s : V → ℕ)
    (hg : ∀ k, (F.θ k * γ k)^2 ≤ 4 / m) :
    norm 4 ((F.still γ site).frozenTwo s - ((F.cut t ht).still γ site).frozenTwo s) ≤
      √(4 / m) * norm 2 (initThree F) := by
  rcases ht.eq_or_lt with he | he
  · subst t
    have h₀ : ((F.cut F.τ ht).still γ site).frozenTwo s = (F.still γ site).frozenTwo s := rfl
    rw [h₀,sub_self,Schatten.norm_zero (by norm_num)]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg 2 _)
  let i : Fin K := ⟨t,he.trans_le F.τ_le⟩
  have hi : F.τ = i.val+1 := by change F.τ = t+1; omega
  let A : Matrix V V ℝ := Matrix.of fun x y => F.three 0 (site i) x y
  have h₁ : |F.θ i * γ i| ≤ √(4 / m) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hg i)
  refine (norm_four_le_two _).trans (le_trans (norm_two_le (N := (F.θ i * γ i) • A) ?_) ?_)
  · intro x y
    rw [Matrix.sub_apply,still_step i hi,Matrix.smul_apply,smul_eq_mul]
    by_cases h : i.val < min (s x) (s y)
    · rw [ite_eq_left h]; exact le_rfl
    · rw [ite_eq_right h,abs_zero]; exact abs_nonneg _
  · rw [Schatten.norm_smul (by norm_num)]
    exact mul_le_mul h₁ (slice_le F _) (norm_nonneg 2 _) (Real.sqrt_nonneg _)

theorem phase_stopped {N : ℕ} {δ₁ : Fin K → V → ℝ} {δ₂ : Fin K → V → V → ℝ} {l b : ℝ}
    {step : V × Fin m ≃ Fin K} {α : Type} [Fintype α] [DecidableEq α]
    (h : Observed F step start γ δ₁ δ₂ l N) (hl : l ≤ 4) (ht : t ≤ F.τ)
    (ht' : F.τ ≤ t+1) (f : V → α) (hb : 0 ≤ b)
    (h₀ : phaseCharge (initialPhase (F.cut t ht) step start γ) f ≤ b)
    (h₁ : √(4 / m) * norm 2 (initThree F) ≤ b) :
    phaseCharge (initialPhase F step start γ) f ≤ 3*b :=
  phase_step _ _ _ hb h₀ fun _ => (still_le ht ht' _ _ (fun k =>
    (h.gain k).trans (div_le_div_of_nonneg_right hl (Nat.cast_nonneg m)))).trans h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
