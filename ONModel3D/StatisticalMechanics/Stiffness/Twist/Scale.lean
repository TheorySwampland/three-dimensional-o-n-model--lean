module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Symbol

/-! The symbol has one modulus of continuity at every small scale. The phase
of the displacement only adds a term of the order of the momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

variable {K : Site → ℝ} {B C : ℝ} {k l d : Momentum}

theorem norm_sq_le_momentumSq (k : Momentum) : ‖k‖^2 ≤ momentumSq k := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
    Finset.univ_nonempty (fun i => ‖k i‖₊)
  have hk : ‖k‖ = |k i| := by rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]
  rw [hk, sq_abs]
  exact Finset.single_le_sum (f := fun i => (k i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem momentumSq_le (k : Momentum) : momentumSq k ≤ 3 * ‖k‖^2 := by
  have h (i : Fin 3) : (k i)^2 ≤ ‖k‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm k i) 2
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  simp

theorem mem_zone_of_le (h : ∀ i, |k i| ≤ 1) : k ∈ zone :=
  ⟨fun i => by have := (abs_le.mp (h i)).1; linarith [Real.two_le_pi],
    fun i => by have := (abs_le.mp (h i)).2; linarith [Real.two_le_pi]⟩

theorem norm_phase_sub_le (d k l : Momentum) :
    ‖phase d l - phase d k‖ ≤ 3 * ‖d‖ * ‖k - l‖ := by
  have h : phase d l = phase d (l - k) * phase d k := by
    rw [phase, phase, phase, ← Complex.exp_add]
    congr 1
    push_cast [Pi.sub_apply]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : phase d l - phase d k = (phase d (l - k) - 1) * phase d k := by rw [h]; ring
  rw [h1, norm_mul, norm_phase, mul_one, norm_sub_rev k l, phase]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg]
  have hi (i : Fin 3) : |(l - k) i * d i| ≤ ‖d‖ * ‖l - k‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm d i) (norm_le_pi_norm (l - k) i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  simp
  ring

theorem isScaleRegular (h : IsTame K C) (hB : ∀ n k, ‖transform K (fejer n) k‖ ≤ B)
    (d : Momentum) : IsScaleRegular 0 (symbol K d) := by
  refine ⟨⟨B, fun k hk h0 => ?_⟩, fun ε hε => ?_⟩
  · rw [pow_zero, one_mul, symbol, norm_mul, norm_phase, one_mul]
    exact norm_limit_le h hB hk h0
  obtain ⟨η,hη,_,hm⟩ := limit_modulus h (half_pos hε)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  let ζ := min η (ε / (2 * (3 * ‖d‖ * 4 * B + 1)))
  have hζ : 0 < ζ := lt_min hη (by positivity)
  refine ⟨ζ^2 / 3, by positivity, fun k l h0 hk hl hd => ?_⟩
  have hkz := mem_zone_of_le hk
  have h1 : ‖k - l‖ ≤ ζ * ‖k‖ := by
    have h2 := (norm_sq_le_momentumSq (l - k)).trans (hd.trans
      (mul_le_mul_of_nonneg_left (momentumSq_le k) (by positivity)))
    rw [norm_sub_rev k l]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp (h2.trans_eq ?_)
    ring
  have h4 := norm_le_four hkz
  obtain ⟨hl0,h3⟩ := hm k l hkz h0 (mem_zone_of_le hl) h4
    (h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg k)))
  rw [pow_zero, one_mul, symbol, symbol]
  have he : phase d l * limit K l - phase d k * limit K k =
      phase d l * (limit K l - limit K k) + (phase d l - phase d k) * limit K k := by ring
  have h5 : ‖(phase d l - phase d k) * limit K k‖ ≤ ε / 2 := by
    rw [norm_mul]
    refine (mul_le_mul ((norm_phase_sub_le d k l).trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left h4 hζ.le)) (by positivity)))
        (norm_limit_le h hB hkz h0) (norm_nonneg _) (by positivity)).trans ?_
    have h6 : ζ * (2 * (3 * ‖d‖ * 4 * B + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [h6, hζ]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_phase, one_mul]
  linarith only [h3, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
