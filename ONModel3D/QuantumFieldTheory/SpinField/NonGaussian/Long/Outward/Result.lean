module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Cancellation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Time

/-! One-sided transfer at each qualifying radius, then the smoothed
time bound with the actual magnetic box sums. The comparison constant
is independent of the selected number of binary steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open Filter MeasureTheory Threshold Qualification
open Critical (Spacing slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2} {ρ C ε : ℝ}

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 1 ≤ C) :
    Range.Outward (amplitude ν) (axial ν) (boxSum ν) ρ C := by
  intro K hK
  have hκ := inv_pos.mpr hK
  obtain ⟨L,δ,hL,hδ,h⟩ := inner_fraction hν hρ hρ' hC hκ
  obtain ⟨d,hd,hshift⟩ := shift_lower hν hκ (4*L+3)
  have hcol := column_pos L hd
  refine ⟨transferCost L d δ K⁻¹,by unfold transferCost; positivity,fun m => ?_⟩
  obtain ⟨a,ha,hg⟩ := multiple_lower hν hκ (2^m)
  have hs := slidingConstant_pos
  have hsmall := deficit_pair hν hF hW hL (by positivity : 0 < (2:ℕ)^m)
    hδ (by positivity : 0 < (d*(a/slidingConstant))^2/2)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ) < 2)).eventually hsmall,eventually_ge_atTop 1] with i hi hi' hr hstart
  have hR : 0 < (2:ℕ)^i := by positivity
  have hpow : 0 < (2:ℕ)^m := by positivity
  have he : Even ((2:ℕ)^i) := Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega)
  have hu := Nat.le_mul_of_pos_left ((2:ℕ)^i) hpow
  have hl := density_of_start hK hstart
  have hdens : a/slidingConstant * boxDensity ν (2^m*2^i) ≤ axial ν (2^m*2^i) :=
    (mul_le_mul_of_nonneg_left (density_multiple hν hR hu)
      (div_pos ha hs).le).trans ((by field_simp : a/slidingConstant *
        (slidingConstant * boxDensity ν (2^i)) = a * boxDensity ν (2^i)).le.trans (hg _ hR he hl))
  obtain ⟨x,hx,y,hy,hloss⟩ := hi
  obtain ⟨E,hE,hsize,hsig⟩ := h i hi' hr hl y
  rw [Nat.add_comm i m,pow_add]
  exact cancel hν hL hR (Nat.mul_pos hpow hR) hκ hd hδ (div_pos ha hs) hl hdens
    (hshift _ hR he hl _ hu) hx hy hE hsize hsig (hloss E hE hsize)

theorem time_bound (hν : IsFreeBoundaryState betaChi ν)
    (hF : IsNormalized ν F) (hW : VanishingFourth ν F)
    (hρ : 3/2 < ρ) (hρ' : ρ < 3) (hC : 0 < C) (he : 0 < ε) :
    ∃ p : ℝ, ρ < p ∧ p < 3 ∧ ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ∀ᶠ v : ℕ in atTop,
      Charge.Regular (amplitude ν) (-ρ) C (2^v) → ∀ j ≤ k, j ≤ v →
        Range.time (amplitude ν) p (2^(v-j)) ≤ M * (2:ℝ)^(ε*j) *
          (((2:ℝ)^v)^3 * amplitude ν (2^v) * boxSum ν (2^(v-j)) / boxSum ν (2^v)) := by
  have hp : 0 ≤ ρ := by linarith only [hρ]
  refine Range.smoothed_time (amplitude_pos hν) (amplitude_antitone hν)
    (axial_pos hν) (boxSum_pos hν) (boxSum_mono hν) Critical.pointDecayConstant_pos
    ?_ hρ hρ' hC he (shell_free hν hp hρ' C)
    (fun _ h ht => shell_free hν (hp.trans h.le) ht _)
    (fun _ h ht => transfer hν hF hW (hp.trans h.le) ht
      (Real.one_le_rpow (by norm_num) (hp.trans h.le)))
  intro i
  have hi := axial_upper hν (by positivity : 0 < (2:ℕ)^i)
  rw [Nat.cast_pow,Nat.cast_two,le_div_iff₀ (by positivity)] at hi
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
