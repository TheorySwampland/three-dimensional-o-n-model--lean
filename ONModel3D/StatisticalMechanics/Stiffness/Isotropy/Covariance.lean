module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Symbol
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Linear

/-! Symmetries of the twist symbols at nonzero momenta of the open cube. The
symbols are real and symmetric in the two spatial labels, covariant under
signed permutations, and annihilated by the lattice momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open scoped ComplexConjugate
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState signedPermutation)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- Complex conjugation reflects a real kernel. -/
theorem symbol_conj {K : Site → ℝ} {d : Momentum} {F : Momentum → ℂ} (hF : HasSymbol K d F) :
    HasSymbol (fun x => K (-x)) (-d) (fun k => conj (F k)) := by
  refine ⟨Complex.conjLIE.integrable_comp_iff.mpr hF.1,
    Complex.continuous_conj.comp_continuousOn hF.2.1, fun x => ?_⟩
  have h := congrArg conj (hF.2.2 (-x))
  rw [Complex.conj_ofReal, map_div₀, ← integral_conj] at h
  rw [h]
  congr 1
  · refine integral_congr_ae (.of_forall fun k => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
      ← mul_neg, ← Complex.ofReal_neg, ← Finset.sum_neg_distrib]
    congr 4
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg]
    ring
  · rw [map_pow, map_mul, Complex.conj_ofReal, map_ofNat]

theorem midpoint_swap (i j : Fin 3) : midpoint j i = -midpoint i j := by
  unfold midpoint
  rw [← neg_div, neg_sub]

/-- One symbol for every pair of spatial labels. -/
def HasTensor (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (F : Fin 3 → Fin 3 → Momentum → ℂ) : Prop :=
  ∀ i j, HasSymbol (twist β ν T T i j) (midpoint i j) (F i j)

variable {F : Fin 3 → Fin 3 → Momentum → ℂ} {k : Momentum}

theorem HasTensor.swap (h : HasTensor β ν T F) (ht : IsTranslationInvariant ν) (i j : Fin 3)
    (hk : k ∈ interior zone \ {0}) : F j i k = conj (F i j k) := by
  have hc := symbol_conj (h i j)
  rw [← midpoint_swap] at hc
  simp only [← twist_swap ht j i] at hc
  exact symbol_unique (h j i) hc hk.1 hk.2

private theorem turn_midpoint {π : Equiv.Perm (Fin 3)} {e : Fin 3 → ℤ}
    (he : ∀ i, e i = 1 ∨ e i = -1) (l m i : Fin 3) :
    (e i : ℝ) * midpoint (π l) (π m) (π i) =
      ((reversal e l - reversal e m) i : ℝ) + midpoint l m i := by
  have hs (a : Fin 3) : (e i : ℝ) * (Pi.single (π a) 1 : Momentum) (π i) =
      (Pi.single a 1 : Momentum) i - 2 * (reversal e a i : ℝ) := by
    by_cases ha : i = a
    · subst i
      rcases he a with h | h
      · simp [reversal, h]
      · simp [reversal, h]
        norm_num
    · by_cases h : e a = 1 <;> simp [reversal, h, ha]
  have h₁ := hs l
  have h₂ := hs m
  simp only [midpoint, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply]
  push_cast
  linear_combination (h₂ - h₁) / 2

theorem HasTensor.turn (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (π : Equiv.Perm (Fin 3)) {e : Fin 3 → ℤ}
    (he : ∀ i, e i = 1 ∨ e i = -1) (l m : Fin 3) (hk : k ∈ interior zone \ {0}) :
    F (π l) (π m) k = e l * e m * F l m (turnMap π (fun i => (e i : ℝ)) k) := by
  have hε (i : Fin 3) : (e i : ℝ) = 1 ∨ (e i : ℝ) = -1 := by
    rcases he i with h | h <;> simp [h]
  have ht := (symbol_turn hε (h l m) (fun _ => rfl) (reversal e l - reversal e m)
    (midpoint (π l) (π m)) (turn_midpoint he l m)).const_mul ((e l : ℝ) * e m)
  simp only [← twist_turn hr hT he] at ht
  have := symbol_unique (h (π l) (π m)) ht hk.1 hk.2
  rw [this]
  push_cast
  rfl

theorem HasTensor.symm (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (i j : Fin 3) (hk : k ∈ interior zone \ {0}) :
    F i j k = F j i k := by
  have hε (i : Fin 3) : (fun _ : Fin 3 => (-1:ℝ)) i = 1 ∨ (fun _ : Fin 3 => (-1:ℝ)) i = -1 := .inr rfl
  have ht := symbol_turn (π := Equiv.refl _) hε (h j i) (e := fun _ => -1) (fun _ => by norm_num) 0
    (midpoint i j) (fun a => by simp [midpoint_swap i j])
  have hs (x : Site) : twist β ν T T j i
      (signedPermutation (Equiv.refl _) (fun _ => -1) x + 0) = twist β ν T T i j x := by
    rw [twist_swap hr.stationary i j, add_zero]
    congr 1
    funext a
    simp [signedPermutation]
  simp only [hs] at ht
  have h₁ := symbol_unique (h i j) ht hk.1 hk.2
  have h₂ := h.turn hr hT (Equiv.refl _) (e := fun _ => -1) (fun _ => .inr rfl) j i hk
  simp only [Equiv.refl_apply, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_neg, one_mul] at h₂
  exact h₁.trans h₂.symm

theorem HasTensor.real (h : HasTensor β ν T F) (hr : IsReflectionPositiveState ν.toMeasure)
    (hT : T.adjoint = -T) (i j : Fin 3) (hk : k ∈ interior zone \ {0}) :
    ((F i j k).re : ℂ) = F i j k := by
  rw [← Complex.conj_eq_iff_re, ← h.swap hr.stationary i j hk]
  exact h.symm hr hT j i hk

/-- The lattice momentum annihilates the symbol. -/
theorem HasTensor.closed (h : HasTensor β ν T F) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hT : T.adjoint = -T) (j : Fin 3) (hk : k ∈ interior zone \ {0}) :
    ∑ i, (Real.sin (k i / 2) : ℂ) * F i j k = 0 := by
  have hs := Reads.sum Finset.univ fun i : Fin 3 =>
    (reads_of_symbol (h i j)).sub ((reads_of_symbol (h i j)).shift (Pi.single i 1))
  have hz : Reads (fun x : Site => ∑ i : Fin 3,
      (twist β ν T T i j x - twist β ν T T i j (x + Pi.single i 1))) (fun _ => 0) :=
    ⟨integrableOn_zero, fun x => by simp [twist_divergence_self ht hg hT j x]⟩
  have hc (i : Fin 3) := symbol_continuousAt (h i j) hk.1 hk.2
  have he := hs.unique hz hk.1 (by
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((continuous_phase _).continuousAt.mul (hc i)).sub
      ((continuous_wave _).continuousAt.mul ((continuous_phase _).continuousAt.mul (hc i))))
    continuousAt_const
  have hp (i : Fin 3) : phase (midpoint i j) k * F i j k -
      wave (Pi.single i 1) k * (phase (midpoint i j) k * F i j k) =
        phase ((Pi.single j 1 : Momentum) / 2) k * (-2 * Complex.I) *
          ((Real.sin (k i / 2) : ℂ) * F i j k) := by
    have e₁ : phase (midpoint i j) k = phase ((Pi.single j 1 : Momentum) / 2) k *
        Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [phase, phase, ← Complex.exp_add]
      congr 1
      have : ∑ a, k a * midpoint i j a =
          ∑ a, k a * ((Pi.single j 1 : Momentum) / 2) a - k i / 2 := by
        simp only [midpoint, Pi.div_apply, Pi.sub_apply, Pi.ofNat_apply, sub_div, mul_sub,
          Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
        simp
        ring
      rw [this]
      push_cast
      ring
    have e₂ : wave (Pi.single i 1) k = Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [wave_single, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e₃ : Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [e₁, e₂, Complex.ofReal_sin, Complex.sin]
    linear_combination (-(phase ((Pi.single j 1 : Momentum) / 2) k * F i j k *
      Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I))) * e₃ +
      phase ((Pi.single j 1 : Momentum) / 2) k * F i j k *
        (Complex.exp (-((k i / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((k i / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I_mul_I
  simp only [hp, ← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
