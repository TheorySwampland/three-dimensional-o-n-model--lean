module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement

/-! Symbols at a fixed displacement and the relative modulus of continuity
are stable under real linear combinations of kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open MeasureTheory

variable {K L : Site → ℝ} {d : Momentum} {F G : Momentum → ℂ} {s : ℕ}

private theorem integrable_wave (hF : IntegrableOn F zone) (d : Momentum) (x : Site) :
    IntegrableOn (fun k => Complex.exp (Complex.I * (∑ i, k i * ((x i : ℝ) + d i) : ℝ)) * F k)
      zone := by
  refine Integrable.bdd_mul (c := 1) hF (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun k => ?_)
  rw [mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem hasSymbol_zero : HasSymbol 0 d 0 :=
  ⟨integrableOn_zero,continuousOn_const,fun x => by simp⟩

theorem HasSymbol.add (hF : HasSymbol K d F) (hG : HasSymbol L d G) :
    HasSymbol (fun x => K x + L x) d (fun k => F k + G k) := by
  refine ⟨hF.1.add hG.1,hF.2.1.add hG.2.1,fun x => ?_⟩
  rw [Complex.ofReal_add,hF.2.2 x,hG.2.2 x,← add_div,
    ← integral_add (integrable_wave hF.1 d x) (integrable_wave hG.1 d x)]
  congr 2 with k
  rw [mul_add (Complex.exp _)]

theorem HasSymbol.const_mul (hF : HasSymbol K d F) (c : ℝ) :
    HasSymbol (fun x => c * K x) d (fun k => (c : ℂ) * F k) := by
  refine ⟨Integrable.const_mul hF.1 _,continuousOn_const.mul hF.2.1,fun x => ?_⟩
  simp only [mul_left_comm _ (c : ℂ)]
  rw [integral_const_mul,mul_div_assoc,← hF.2.2 x,Complex.ofReal_mul]

theorem isScaleRegular_zero : IsScaleRegular s 0 :=
  ⟨⟨0,fun _ _ _ => by simp⟩,fun ε hε => ⟨1,one_pos,fun _ _ _ _ _ _ => by simpa using hε.le⟩⟩

private theorem power_nonneg (k : Momentum) : 0 ≤ momentumSq k ^ s :=
  pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) s

theorem IsScaleRegular.add (hF : IsScaleRegular s F) (hG : IsScaleRegular s G) :
    IsScaleRegular s (fun k => F k + G k) := by
  obtain ⟨C,hC⟩ := hF.bound
  obtain ⟨D,hD⟩ := hG.bound
  refine ⟨⟨C + D,fun k hk h0 => ?_⟩,fun ε hε => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (power_nonneg k)).trans ?_
    rw [mul_add]
    exact add_le_add (hC k hk h0) (hD k hk h0)
  · obtain ⟨δ,hδ,h₁⟩ := hF.modulus (ε / 2) (half_pos hε)
    obtain ⟨η,hη,h₂⟩ := hG.modulus (ε / 2) (half_pos hε)
    refine ⟨min δ η,lt_min hδ hη,fun k l h0 hk hl hd => ?_⟩
    have hS : 0 ≤ momentumSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (power_nonneg k)).trans ?_
    rw [mul_add,← add_halves ε]
    exact add_le_add
      (h₁ k l h0 hk hl (hd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hS)))
      (h₂ k l h0 hk hl (hd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hS)))

theorem IsScaleRegular.const_mul (hF : IsScaleRegular s F) (c : ℂ) :
    IsScaleRegular s (fun k => c * F k) := by
  obtain ⟨C,hC⟩ := hF.bound
  refine ⟨⟨‖c‖ * C,fun k hk h0 => ?_⟩,fun ε hε => ?_⟩
  · rw [norm_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hC k hk h0) (norm_nonneg _)
  · obtain ⟨δ,hδ,h⟩ := hF.modulus (ε / (‖c‖ + 1)) (by positivity)
    refine ⟨δ,hδ,fun k l h0 hk hl hd => ?_⟩
    rw [← mul_sub,norm_mul,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (h k l h0 hk hl hd) (norm_nonneg _)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg c]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
