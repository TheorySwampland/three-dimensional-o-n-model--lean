module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Single
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Circle
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Average

/-! The average over the signs of one component is a gas of loops of weight one half.
Each site contributes an even power of the component divided by its moment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory FixedCenter.Large.Sign

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

/-- The even powers of one component divided by the moments. -/
def axial (z : Option I → ℝ) (q : Option I → ℕ) : ℝ≥0∞ :=
  ∏ o, ENNReal.ofReal (z o ^ 2) ^ q o * (half (q o))⁻¹

/-- The component with changed signs. The additional site has component zero. -/
def signed (z : Option I → ℝ) (ε : I → ℤˣ) (o : Option I) : ℝ :=
  o.elim 0 fun i => FixedCenter.Large.Sign.unit (ε i) * z (some i)

/-- The average of a monomial over the signs. -/
def signValue (z : Option I → ℝ) (m : Option I → ℕ) : ℝ :=
  ∏ o, (if Even (m o) then 1 else 0) * (z o ^ 2) ^ (m o / 2)

omit [DecidableEq I] in
theorem signValue_eq (z : Option I → ℝ) (m : Option I → ℕ) :
    ENNReal.ofReal (signValue z m) = even (axial z) m := by
  classical
  rw [signValue, ENNReal.ofReal_prod_of_nonneg fun o _ => mul_nonneg (by split_ifs <;> simp)
    (pow_nonneg (sq_nonneg _) _)]
  by_cases h : ∀ o, Even (m o)
  · have hm : m = (fun o => m o / 2) + fun o => m o / 2 := funext fun o => by
      obtain ⟨k,hk⟩ := h o
      simp only [Pi.add_apply]
      omega
    rw [even, tsum_eq_single (fun o => m o / 2) fun q hq => ite_eq_right fun hc => hq ?_]
    · rw [ite_eq_left hm, halves, axial, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun o _ => ?_
      rw [ite_eq_left (h o), one_mul, ENNReal.ofReal_pow (sq_nonneg _), mul_left_comm,
        ENNReal.mul_inv_cancel (half_pos _) (half_ne_top _), mul_one]
    · funext o
      have := congrFun hc o
      simp only [Pi.add_apply] at this
      omega
  · obtain ⟨o,ho⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ o) (by simp [ho]), even]
    refine (tsum_eq_zero_iff.mpr fun q => ite_eq_right fun hc => ho ?_).symm
    exact ⟨q o,congrFun hc o⟩

theorem sum_signed {z : Option I → ℝ} (hz : z none = 0) (m : Option I → ℕ) :
    (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ, ∏ o, signed z ε o ^ m o = signValue z m := by
  have h0 : (0:ℝ) ^ m none = (if Even (m none) then 1 else 0) * (z none ^ 2) ^ (m none / 2) := by
    rw [hz]
    by_cases h : m none = 0
    · simp [h]
    · rw [zero_pow h]
      split_ifs with he
      · obtain ⟨k,hk⟩ := he
        rw [zero_pow two_ne_zero, zero_pow (by omega), mul_zero]
      · rw [zero_mul]
  have hc : (Fintype.card (I → ℤˣ) : ℝ)⁻¹ = ∏ _i : I, (2⁻¹ : ℝ) := by
    rw [Finset.prod_const, Fintype.card_fun, Finset.card_univ, inv_pow]
    simp
  simp only [Fintype.prod_option, signValue, signed, Option.elim, ← Finset.mul_sum]
  rw [h0, mul_left_comm]
  refine congrArg _ ?_
  have hp := (Finset.prod_univ_sum (fun _ : I => (Finset.univ : Finset ℤˣ))
    fun i t => (FixedCenter.Large.Sign.unit t * z (some i)) ^ m (some i)).symm
  rw [Fintype.piFinset_univ] at hp
  rw [hp, hc, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mean_unit _ _

/-- The average over the signs is a gas of loops. -/
theorem sign_loops (u v : E → I) {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) {z : Option I → ℝ}
    (hz : z none = 0) (h1 : ∀ o, |z o| ≤ 1) :
    ENNReal.ofReal ((Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε : I → ℤˣ,
      Real.exp (∑ k, A k * (signed z ε (head u k) * signed z ε (tail v k)))) =
      soup (loopVisits (source (head u) (tail v)))
        (fun l => 2⁻¹ * loopWeight (source (head u) (tail v)) (target (head u) (tail v))
          (share fun k => ENNReal.ofReal (A k)) l) (axial z) 0 := by
  let _ : MeasurableSpace (I → ℤˣ) := ⊤
  let c : ℝ := (Fintype.card (I → ℤˣ) : ℝ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hs (ε : I → ℤˣ) (o : Option I) : |signed z ε o| ≤ 1 := by
    cases o with
    | none => simp [signed]
    | some i => simpa [signed, abs_mul, abs_unit] using h1 (some i)
  let χ (k : E ⊕ I) (ε : I → ℤˣ) : ℂ := ((signed z ε (head u k) * signed z ε (tail v k) : ℝ) : ℂ)
  let ψ (m : Option I → ℕ) (ε : I → ℤˣ) : ℂ := ((c * ∏ o, signed z ε o ^ m o : ℝ) : ℂ)
  have hsum (F : (I → ℤˣ) → ℝ) : ∫ ε, (F ε : ℂ) ∂Measure.count = ((∑ ε, F ε : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_count]
  have hu (f : Option I → ℝ) (y : Option I) : ∏ o, f o ^ unit y o = f y := by
    rw [Finset.prod_eq_single y (fun o _ ho => by simp [unit, ho])
      fun h => absurd (Finset.mem_univ _) h]
    simp [unit]
  have hv (m : Option I → ℕ) : 0 ≤ signValue z m := Finset.prod_nonneg fun o _ =>
    mul_nonneg (by split_ifs <;> simp) (pow_nonneg (sq_nonneg _) _)
  have h := soup_character (ν := (Measure.count : Measure (I → ℤˣ)))
    (μ := edgeCount (head u) (tail v)) (χ := χ) (ψ := ψ) (C := c) (H := signValue z) hA
    (fun _ => measurable_from_top) (fun _ => measurable_from_top) (fun k ε => ?_) (fun m ε => ?_)
    (fun m k ε => ?_) hv (fun m => ?_) 0
  · rw [← soup_undirected, ← funext (signValue_eq z), h]
    refine congrArg ENNReal.ofReal ?_
    have he (ε : I → ℤˣ) : ψ 0 ε * Complex.exp (exponent A χ ε) = ((c * Real.exp (∑ k, A k *
        (signed z ε (head u k) * signed z ε (tail v k))) : ℝ) : ℂ) := by
      simp only [ψ, χ, exponent, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
      push_cast
      rfl
    simp only [he]
    rw [hsum, Complex.ofReal_re, Finset.mul_sum]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs _ _)).trans (hs _ _)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, Finset.abs_prod]
    refine mul_le_of_le_one_right hc (Finset.prod_le_one₀ (fun o _ => abs_nonneg _) fun o _ => ?_)
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hs _ _)
  · simp only [ψ, χ, ← Complex.ofReal_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib,
      edgeCount, hu, mul_assoc]
  · rw [hsum, ← Finset.mul_sum, sum_signed hz]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
