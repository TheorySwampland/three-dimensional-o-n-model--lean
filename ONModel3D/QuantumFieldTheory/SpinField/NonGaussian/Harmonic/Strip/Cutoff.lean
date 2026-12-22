module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Parameter

/-! Convert the uniform real insertion estimates into a local strip bound. The exponential type is the sum of the two inverse spacing exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Real (exp log)
variable {a d q c K ρ : ℝ}

theorem of_approximants (hD : 0 < D)
    (hf : ∀ j z, z ∈ pane w b → DifferentiableAt ℂ (F j) z)
    (hu : ∀ j z, z ∈ pane w b → ‖F j z‖ ≤ D * 256^j)
    (he : ∀ j (x : ℝ), |x| < w → ‖F j x - p x‖ ≤ D * exp (-exp (loss d b + 128*4^j))) :
    Steps p w b d (257*D) F := by
  refine ⟨by positivity,hf,fun z hz => ?_,?_,?_,?_⟩
  · exact (hu 0 z hz).trans (by rw [pow_zero,mul_one]; linarith)
  · intro j z hz
    refine (norm_sub_le _ _).trans ((add_le_add (hu _ z hz) (hu j z hz)).trans_eq ?_)
    rw [pow_succ]; ring
  · intro j x hx
    have ht : (4:ℝ)^j ≤ 4^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hh := he (j+1) x hx
    have hh' : ‖F (j+1) x - p x‖ ≤ D * exp (-exp (loss d b + 128*4^j)) := by
      refine hh.trans ?_
      gcongr
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ (p x)).trans ?_
    rw [dist_eq_norm,dist_eq_norm]
    refine (add_le_add hh' (he _ x hx)).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((show D+D ≤ 257*D by linarith).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))) (Real.exp_nonneg _)
  intro x hx
  have ht : Tendsto (fun j : ℕ => loss d b + 128*(4:ℝ)^j) atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (M-loss d b)] with n hn
    linarith only [hn,geom n,Nat.cast_nonneg (α := ℝ) n]
  have hz := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_exp_atTop.comp ht))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => he j x hx) ?_)
  simpa only [mul_zero,Function.comp_def] using hz.const_mul D

def Cutoffs (a : ℝ) (p : ℝ → ℂ) (w : ℝ) : Prop :=
  ∃ A ρ c q₀ : ℝ, 0 < A ∧ 0 ≤ ρ ∧ 0 < c ∧
    ∀ b > 0, ∀ q ≥ q₀, ∃ u : ℂ → ℂ,
      (∀ z ∈ pane w b, DifferentiableAt ℂ u z) ∧
      (∀ z ∈ pane w b, ‖u z‖ ≤ A * exp (a*b) * q^4) ∧
      (∀ x : ℝ, |x| < w → ‖u x - p x‖ ≤ A * exp (ρ*b) * exp (-(c*exp (q/16))))

theorem Cutoffs.strip (h : Cutoffs a p w) (hw : 0 < w) (ha : 0 ≤ a) : At a p 0 := by
  obtain ⟨A,ρ,c,q₀,hA,hρ,hc,hh⟩ := h
  let d := Real.pi/w
  have hd : 0 < d := div_pos Real.pi_pos hw
  obtain ⟨D,hD,hq,hsize⟩ := choose_size q₀ ρ d c
  have hp : 0 < D := zero_lt_one.trans_le hD
  apply of_steps (C := 257*(A*D^4)) hw (by positivity)
  intro b hb
  have hu (j : ℕ) : q₀ ≤ parameter D b j := hq.trans (le_parameter hp.le hb.le j)
  choose F hf hbound he using fun j => hh b hb _ (hu j)
  refine ⟨F,?_⟩
  rw [mul_assoc 257]
  have hL : A ≤ A*D^4 * growth a b :=
    (le_mul_of_one_le_right hA.le (one_le_pow₀ hD)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by linarith)) (Real.one_le_exp (mul_nonneg ha hb.le))))
  apply of_approximants (hA.trans_le hL) hf
  · intro j z hz
    refine (hbound j z hz).trans_eq ?_
    rw [parameter,growth,mul_pow,mul_pow,← pow_mul,Nat.mul_comm j,pow_mul]
    ring
  intro j x hx
  refine (he j x hx).trans ?_
  rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
  exact mul_le_mul hL (Real.exp_le_exp.mpr (exponent hd hc hb.le hρ j (hsize b hb.le j)))
    (Real.exp_nonneg _) (hA.le.trans hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
