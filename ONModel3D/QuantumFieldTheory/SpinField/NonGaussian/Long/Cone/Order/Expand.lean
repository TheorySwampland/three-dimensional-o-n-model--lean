module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Mean

/-! Uniform expansion of the averages in a small source. The source is a signed linear combination of the spins, so on the compact spin space the remainders of the exponential are uniform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Prediction Bridge.Chain.Projection
open StatisticalMechanics.PhaseDiagram
open scoped Topology ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)
  {q : I → ℝ}

/-- Uniform convergence passes to the averages. -/
theorem average_limit {Φ : ℝ → (I → Circle) → ℂ} {Ψ : (I → Circle) → ℂ}
    (hΦ : ∀ t, Continuous (Φ t)) (hΨ : Continuous Ψ) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t z, 0 < t → t < δ → ‖Φ t z - Ψ z‖ ≤ t * C) :
    Tendsto (fun t => average g q (Φ t)) (𝓝[>] 0) (𝓝 (average g q Ψ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hz : Tendsto (fun t : ℝ => t * C) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const C
    rw [zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have he : average g q (Φ t) - average g q Ψ = average g q fun z => Φ t z - Ψ z := by
    have ha := average_add g (q := q) (Φ := fun z => Φ t z - Ψ z) ((hΦ t).sub hΨ) hΨ
    simp only [sub_add_cancel] at ha
    rw [show average g q (Φ t) = _ from ha,add_sub_cancel_right]
  rw [Real.dist_eq,he]
  exact average_abs g ((hΦ t).sub hΨ) fun z => h t z ht.1 ht.2

private theorem expand_one {w : ℂ} {C t : ℝ} (hw : ‖w‖ ≤ C) (ht : 0 < t) (hs : t * C ≤ 1) :
    ‖(Complex.exp ((t:ℂ) * w) - 1) / t - w‖ ≤ t * C^2 := by
  have hn : ‖(t:ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hb := Complex.norm_exp_sub_one_sub_id_le (x := (t:ℂ)*w)
    (hn ▸ (mul_le_mul_of_nonneg_left hw ht.le).trans hs)
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show (Complex.exp ((t:ℂ)*w) - 1)/t - w = (Complex.exp ((t:ℂ)*w) - 1 - (t:ℂ)*w)/t by
    field_simp,norm_div,Complex.norm_real,Real.norm_of_nonneg ht.le,div_le_iff₀ ht]
  refine hb.trans ?_
  rw [hn,mul_pow]
  have := pow_le_pow_left₀ (norm_nonneg w) hw 2
  nlinarith only [mul_le_mul_of_nonneg_left this (sq_nonneg t)]

private theorem expand_two {w : ℂ} {C t : ℝ} (hw : ‖w‖ ≤ C) (ht : 0 < t) (hs : t * C ≤ 1) :
    ‖(Complex.exp ((t:ℂ) * w) - 1 - (t:ℂ) * w) / t^2 - w^2/2‖ ≤ t * C^3 := by
  have hn : ‖(t:ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hb := Complex.exp_bound (x := (t:ℂ)*w)
    (hn ▸ (mul_le_mul_of_nonneg_left hw ht.le).trans hs) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,div_one] at hb
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show (Complex.exp ((t:ℂ)*w) - 1 - (t:ℂ)*w)/t^2 - w^2/2 =
    (Complex.exp ((t:ℂ)*w) - (1 + (t:ℂ)*w + ((t:ℂ)*w)^2/2))/t^2 by field_simp; ring,
    norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le,div_le_iff₀ (pow_pos ht 2)]
  refine hb.trans ?_
  rw [hn,mul_pow]
  have h₃ := pow_le_pow_left₀ (norm_nonneg w) hw 3
  have hc : ((Nat.succ 3 : ℕ):ℝ) * ((Nat.factorial 3 : ℕ) * (3:ℕ):ℝ)⁻¹ ≤ 1 := by
    norm_num [Nat.factorial]
  refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left h₃ (pow_nonneg ht.le 3)]

omit [Fintype I] in
theorem bounded {Φ : (I → Circle) → ℂ} (hΦ : Continuous Φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖Φ z‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun z => (hC z trivial).trans (le_max_left _ _)⟩

variable {Φ w : (I → Circle) → ℂ}

private theorem scale (hΦ : Continuous Φ) {R : ℝ → (I → Circle) → ℂ} {L : (I → Circle) → ℂ}
    (hR : ∀ t, Continuous (R t)) (hL : Continuous L) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t z, 0 < t → t < δ → ‖R t z - L z‖ ≤ t * C) :
    Tendsto (fun t => average g q fun z => Φ z * R t z) (𝓝[>] 0)
      (𝓝 (average g q fun z => Φ z * L z)) := by
  obtain ⟨D,hD,hd⟩ := bounded hΦ
  refine average_limit g (fun t => hΦ.mul (hR t)) (hΦ.mul hL) (C := D*C) hδ fun t z ht hs => ?_
  rw [← mul_sub,norm_mul]
  exact (mul_le_mul (hd z) (h t z ht hs) (norm_nonneg _) hD).trans_eq (by ring)

private theorem small {C : ℝ} (hC : 0 ≤ C) {t : ℝ} (ht : 0 < t) (hs : t < 1/(C+1)) : t * C ≤ 1 := by
  have := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hs
  linarith only [this,ht]

/-- The first order term of a small source. -/
theorem first (hΦ : Continuous Φ) (hw : Continuous w) :
    Tendsto (fun t : ℝ => average g q fun z => Φ z * ((Complex.exp ((t:ℂ) * w z) - 1)/t)) (𝓝[>] 0)
      (𝓝 (average g q fun z => Φ z * w z)) := by
  obtain ⟨C,hC,hc⟩ := bounded hw
  exact scale g hΦ (fun t => ((Complex.continuous_exp.comp (continuous_const.mul hw)).sub
    continuous_const).div_const _) hw (by positivity : 0 < 1/(C+1)) fun t z ht hs =>
      expand_one (hc z) ht (small hC ht hs)

/-- The second order term of a small source. -/
theorem second (hΦ : Continuous Φ) (hw : Continuous w) :
    Tendsto (fun t : ℝ => average g q fun z =>
      Φ z * ((Complex.exp ((t:ℂ) * w z) - 1 - (t:ℂ) * w z)/t^2)) (𝓝[>] 0)
      (𝓝 (average g q fun z => Φ z * (w z^2/2))) := by
  obtain ⟨C,hC,hc⟩ := bounded hw
  exact scale g hΦ (fun t => (((Complex.continuous_exp.comp (continuous_const.mul hw)).sub
    continuous_const).sub (continuous_const.mul hw)).div_const _) ((hw.pow 2).div_const _)
      (by positivity : 0 < 1/(C+1)) fun t z ht hs => expand_two (hc z) ht (small hC ht hs)

/-- The source disappears in the limit. -/
theorem initial (hΦ : Continuous Φ) (hw : Continuous w) :
    Tendsto (fun t : ℝ => average g q fun z => Φ z * Complex.exp ((t:ℂ) * w z)) (𝓝[>] 0)
      (𝓝 (average g q Φ)) := by
  obtain ⟨C,hC,hc⟩ := bounded hw
  have h := scale g (q := q) hΦ (R := fun t z => Complex.exp ((t:ℂ) * w z)) (L := fun _ => 1)
    (fun t => Complex.continuous_exp.comp (continuous_const.mul hw)) continuous_const
    (C := C^2+C) (lt_min (by positivity : 0 < 1/(C+1)) one_pos) fun t z ht hs => by
      have h := expand_one (hc z) ht (small hC ht (hs.trans_le (min_le_left _ _)))
      have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      have hr : Complex.exp ((t:ℂ) * w z) - 1 =
          (t:ℂ) * (((Complex.exp ((t:ℂ) * w z) - 1)/t - w z) + w z) := by
        field_simp
        ring
      rw [hr,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h.trans
        (mul_le_of_le_one_left (sq_nonneg _) (hs.trans_le (min_le_right _ _)).le)) (hc z))) ht.le
  simpa only [mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
