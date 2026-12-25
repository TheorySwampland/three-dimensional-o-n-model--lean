module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Null.Descent

/-! The inequality of the descent for a pairing with one shifted observable, and its
quantitative corollary: if the pairing is small for all far shifts then it is small at the
first one, item 2 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_continuous complex_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {A B : Set Site}
  {Φ Q : SpinConfiguration N → ℂ} {k : ℤ} {n : Normal}

/-- The mean of a product, the second observable moved by `a`. -/
def pairing (ν : ProbabilityMeasure (SpinConfiguration N)) (Φ Q : SpinConfiguration N → ℂ)
    (a : Site) : ℝ := (∫ σ, Φ σ * Q (σ ∘ (a + ·)) ∂ν.toMeasure).re

theorem continuous_move (a : Site) : Continuous fun σ : SpinConfiguration N => σ ∘ (a + ·) :=
  continuous_pi fun x => continuous_apply (a + x)

theorem pairing_eq (hΦ : Continuous Φ) (hQ : Continuous Q) (a : Site) :
    pairing ν Φ Q a = ∫ σ, (Φ σ * Q (σ ∘ (a + ·))).re ∂ν.toMeasure :=
  (integral_re ((hΦ.mul (hQ.comp (continuous_move a))).integrable_of_hasCompactSupport
    (.of_compactSpace _))).symm

/-- A preserving map of the sites may be applied to both factors. -/
theorem integral_push {θ : Site → Site}
    (hθ : MeasurePreserving (fun σ : SpinConfiguration N => σ ∘ θ) ν.toMeasure ν.toMeasure)
    {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
    (∫ σ, f (σ ∘ θ) ∂ν.toMeasure) = ∫ σ, f σ ∂ν.toMeasure := by
  rw [← integral_map hθ.aemeasurable hf.aestronglyMeasurable,hθ.map_eq]

/-- A shift of the second observable moves the mirror. -/
theorem pairing_across (hr : IsReflectionPositiveState ν.toMeasure) (hΦ : Continuous Φ)
    (hQ : Continuous Q) (n : Normal) (k : ℤ) (j : ℕ) :
    pairing ν Φ Q ((j:ℤ) • n.v) =
      across ν n (k - j) (fun σ => Φ (σ ∘ n.mirror k)) fun σ => conj (Q σ) := by
  have h1 (x : Site) : n.mirror k ((j:ℤ) • n.v + x) = n.mirror (k - j) x := by
    simp only [Normal.mirror,map_add,n.ht_zsmul_v]
    rw [show k - (2 * (j:ℤ) + n.ht x) = (k - j - n.ht x) - j by ring,sub_smul _ (j:ℤ)]
    abel
  have h2 := integral_push (ν := ν) (n.mirror_preserving hr k)
    (Complex.continuous_re.comp (hΦ.mul (hQ.comp (continuous_move ((j:ℤ) • n.v)))))
  rw [pairing_eq hΦ hQ]
  refine h2.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
  have h3 : (σ ∘ n.mirror k) ∘ ((j:ℤ) • n.v + ·) = σ ∘ n.mirror (k - j) :=
    funext fun x => congrArg σ (h1 x)
  simp only [Function.comp_apply,Pi.mul_apply,h3,Complex.conj_conj]

theorem echo_conj (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (Q : SpinConfiguration N → ℂ) : echo ν n k (fun σ => conj (Q σ)) = echo ν n k Q := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem echo_mirror (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (k : ℤ)
    (Q : SpinConfiguration N → ℂ) :
    echo ν n k (fun σ => Q (σ ∘ n.mirror k)) = echo ν n k Q := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h1 : (σ ∘ n.mirror k) ∘ n.mirror k = σ :=
    funext fun x => congrArg σ (n.mirror_involutive k x)
  simp only [h1,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The descent. The first observable is below the plane, the second one above. -/
theorem descent (hr : IsReflectionPositiveState ν.toMeasure) (hA : A.Finite)
    (hAs : ∀ x ∈ A, n.ht x ≤ k) (hΦ : Continuous Φ) (hΦl : ∀ σ τ, Set.EqOn σ τ A → Φ σ = Φ τ)
    (hB : B.Finite) (hBs : ∀ x ∈ B, k ≤ n.ht x) (hQ : Continuous Q)
    (hQl : ∀ σ τ, Set.EqOn σ τ B → Q σ = Q τ) (w : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    |pairing ν Φ Q (((w * l : ℕ) : ℤ) • n.v)| ≤ ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
      |pairing ν Φ Q (((w * (l + (i + 1)) : ℕ) : ℤ) • n.v)| +
        Real.sqrt (echo ν n k Φ * echo ν n k Q) / ((m:ℝ) + 1) := by
  have hF : Continuous fun σ : SpinConfiguration N => Φ (σ ∘ n.mirror k) :=
    complex_continuous hΦ n k
  have hG : Continuous fun σ : SpinConfiguration N => conj (Q σ) :=
    Complex.continuous_conj.comp hQ
  have hA' : ∀ x ∈ n.mirror k '' A, k ≤ n.ht x := by
    rintro _ ⟨x,hx,rfl⟩
    have := hAs x hx
    rw [n.ht_mirror]
    omega
  have hFl (σ τ : SpinConfiguration N) (h : Set.EqOn σ τ (n.mirror k '' A)) :
      Φ (σ ∘ n.mirror k) = Φ (τ ∘ n.mirror k) :=
    hΦl _ _ fun x hx => h ⟨x,hx,rfl⟩
  have hGl (σ τ : SpinConfiguration N) (h : Set.EqOn σ τ B) : conj (Q σ) = conj (Q τ) := by
    rw [hQl σ τ h]
  have h1 := form_sq_le (n := n) hr (hA.image _) hA' hF hFl hB hBs hG hGl w hl m
  have h2 := form_bound (n := n) hr (hA.image _) hA' hF hFl w hl m
  have h3 := form_bound (n := n) hr hB hBs hG hGl w hl m
  rw [echo_mirror] at h2
  rw [echo_conj] at h3
  have hm : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have h4 : |form ν n k w l m (fun σ => Φ (σ ∘ n.mirror k)) fun σ => conj (Q σ)| ≤
      Real.sqrt (echo ν n k Φ * echo ν n k Q) / ((m:ℝ) + 1) := by
    rw [le_div_iff₀ hm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow,sq_abs]
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul h2.2 h3.2 h3.1
      (h2.1.trans h2.2))) (sq_nonneg _)).trans_eq ?_
    field_simp
  simp only [form,← pairing_across hr hΦ hQ n k] at h4
  rw [Finset.sum_range_succ',Nat.choose_zero_right,pow_zero,one_mul,Nat.cast_one,one_mul,
    add_zero] at h4
  have h5 : |∑ i ∈ Finset.range m, (-1) ^ (i + 1) * (m.choose (i + 1) : ℝ) *
      pairing ν Φ Q (((w * (l + (i + 1)) : ℕ) : ℤ) • n.v)| ≤
        ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
          |pairing ν Φ Q (((w * (l + (i + 1)) : ℕ) : ℤ) • n.v)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  have h6 (x y : ℝ) : |y| ≤ |x| + |x + y| := by
    have := abs_sub (x + y) x
    rw [add_sub_cancel_left] at this
    linarith
  exact (h6 _ _).trans (add_le_add h5 h4)

/-- A sequence with the inequality of the descent is small at the start if it is small far
away. The constants depend on the bound `M` only. -/
theorem descend_seq (M : ℝ) (K : ℕ) : ∀ {η : ℝ}, 0 < η →
    ∃ (ζ : ℝ) (K' : ℕ), 0 < ζ ∧ ∀ h : ℕ → ℝ,
      (∀ m l : ℕ, 1 ≤ l → |h l| ≤ ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) *
        |h (l + (i + 1))| + M / ((m:ℝ) + 1)) →
      (∀ l, K ≤ l → l ≤ K' → |h l| ≤ ζ) → |h 1| ≤ η := by
  induction K with
  | zero => exact fun {η} hη => ⟨η,1,hη,fun h _ h2 => h2 1 (Nat.zero_le _) le_rfl⟩
  | succ K ih =>
    intro η hη
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · exact ⟨η,1,hη,fun h _ h2 => h2 1 le_rfl le_rfl⟩
    obtain ⟨ζ,K',hζ,h1⟩ := ih hη
    obtain ⟨m,hm⟩ := exists_nat_ge (2 * M / ζ)
    refine ⟨min ζ (ζ / 2 / 2 ^ m),K' + (K + m),by positivity,fun h h2 h3 => h1 h h2 fun l hl hl' => ?_⟩
    rcases hl.eq_or_lt with rfl | hl
    · refine (h2 m K hK).trans ?_
      have h4 : ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) * |h (K + (i + 1))| ≤
          ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) * (ζ / 2 / 2 ^ m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have := Finset.mem_range.mp hi
        gcongr
        exact (h3 _ (by omega) (by omega)).trans (min_le_right _ _)
      have h5 : ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℝ) ≤ 2 ^ m := by
        have h6 := Nat.sum_range_choose m
        rw [Finset.sum_range_succ'] at h6
        exact_mod_cast (Nat.le_add_right _ _).trans h6.le
      rw [← Finset.sum_mul] at h4
      have h7 : (2:ℝ) ^ m * (ζ / 2 / 2 ^ m) = ζ / 2 := by field_simp
      have h8 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ζ / 2 / 2 ^ m)
      have h9 : M / ((m:ℝ) + 1) ≤ ζ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hζ] at hm
        nlinarith
      linarith
    · exact (h3 l hl (by omega)).trans (min_le_left _ _)

/-- Descent for a pairing. On the side `up` the moved observable is above the plane and moves
up, otherwise it is below the plane and moves down. -/
theorem descend (hr : IsReflectionPositiveState ν.toMeasure) {M η : ℝ} (hM : 0 ≤ M)
    (hη : 0 < η) (K : ℕ) : ∃ (ζ : ℝ) (K' : ℕ), 0 < ζ ∧
      ∀ (n : Normal) (up : Bool) (w : ℕ) (k : ℤ) (A B : Set Site)
        (Φ Q : SpinConfiguration N → ℂ), A.Finite → B.Finite →
        (∀ x ∈ A, if up then n.ht x ≤ k else k ≤ n.ht x) →
        (∀ x ∈ B, if up then k ≤ n.ht x else n.ht x ≤ k) → Continuous Φ → Continuous Q →
        (∀ σ τ, Set.EqOn σ τ A → Φ σ = Φ τ) → (∀ σ τ, Set.EqOn σ τ B → Q σ = Q τ) →
        echo ν n k Φ ≤ M → echo ν n k Q ≤ M →
        (∀ l, K ≤ l → l ≤ K' → |pairing ν Φ Q
          ((if up then 1 else -1 : ℤ) • ((w * l : ℕ) : ℤ) • n.v)| ≤ ζ) →
        |pairing ν Φ Q ((if up then 1 else -1 : ℤ) • (w:ℤ) • n.v)| ≤ η := by
  obtain ⟨ζ,K',hζ,h1⟩ := descend_seq M K hη
  refine ⟨ζ,K',hζ,fun n up w k A B Φ Q hA hB hAs hBs hΦ hQ hΦl hQl hE hE' h2 => ?_⟩
  have h3 : 0 ≤ echo ν n k Φ := complex_nonneg hr n hA (by
    cases up
    · exact .inr fun x hx => by simpa using hAs x hx
    · exact .inl fun x hx => by simpa using hAs x hx) hΦ hΦl
  have h4 (m : ℕ) : Real.sqrt (echo ν n k Φ * echo ν n k Q) / ((m:ℝ) + 1) ≤ M / ((m:ℝ) + 1) := by
    gcongr
    refine Real.sqrt_le_iff.mpr ⟨hM,?_⟩
    rw [sq]
    exact mul_le_mul hE hE' (complex_nonneg hr n hB (by
      cases up
      · exact .inl fun x hx => by simpa using hBs x hx
      · exact .inr fun x hx => by simpa using hBs x hx) hQ hQl) hM
  cases up with
  | true =>
    simp only [ite_true,one_smul] at h2 hAs hBs ⊢
    have h5 := h1 (fun l => pairing ν Φ Q (((w * l : ℕ) : ℤ) • n.v)) (fun m l hl =>
      (descent hr hA hAs hΦ hΦl hB hBs hQ hQl w hl m).trans (add_le_add le_rfl (h4 m))) h2
    simpa only [mul_one] using h5
  | false =>
    simp only [Bool.false_eq_true,ite_false,neg_smul,one_smul] at h2 hAs hBs ⊢
    have h6 (a : Site) : pairing ν Φ Q (-a) = pairing ν Q Φ a := by
      rw [pairing_eq hΦ hQ,pairing_eq hQ hΦ]
      have h7 := integral_push (ν := ν) (θ := (a + ·)) (hr.stationary a)
        (Complex.continuous_re.comp (hΦ.mul (hQ.comp (continuous_move (-a)))))
      refine h7.symm.trans (integral_congr_ae (.of_forall fun σ => ?_))
      have h8 : (σ ∘ (a + ·)) ∘ (-a + ·) = σ :=
        funext fun x => congrArg σ (add_neg_cancel_left a x)
      simp only [Function.comp_apply,Pi.mul_apply,h8,mul_comm]
    simp only [h6] at h2 ⊢
    have h5 := h1 (fun l => pairing ν Q Φ (((w * l : ℕ) : ℤ) • n.v)) (fun m l hl =>
      (descent hr hB hBs hQ hQl hA hAs hΦ hΦl w hl m).trans (add_le_add le_rfl
        ((congrArg (fun z => Real.sqrt z / ((m:ℝ) + 1)) (mul_comm _ _)).trans_le (h4 m)))) h2
    simpa only [mul_one] using h5

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
