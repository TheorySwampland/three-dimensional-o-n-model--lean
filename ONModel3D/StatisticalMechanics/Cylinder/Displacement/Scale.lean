module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Pass

/-! At the shortest separation considered here, the field times the
squared separation is at least the hundredth power of the deletion radius.
This leaves room for the cut cost and all fixed geometric constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter

variable {x δ h a D : ℝ}

def lengthScale (δ x : ℝ) := x^(1-δ/3)

def deletion (δ x : ℝ) := x^(δ/300)

theorem length_le (hx : 1 ≤ x) (hδ : 0 < δ) : lengthScale δ x ≤ x :=
  (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hδ] : 1-δ/3 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem available (hx : 0 < x) (hh : x^(-2+δ) ≤ h) :
    (deletion δ x)^100 ≤ h * (lengthScale δ x)^2 := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  rw [lengthScale,deletion,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

theorem radius_far (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x^(δ/600) ≤ deletion δ x - 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop
    (show 0 < δ/600 by positivity)).eventually_ge_atTop 2] with x hx he
  rw [deletion,show δ/300 = δ/600 + δ/600 by ring,Real.rpow_add hx]
  nlinarith only [he]

theorem scale_at (hδ : 0 < δ) (hd : δ < 1) (ha : 0 < a) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, Scale x (lengthScale δ x) (deletion δ x) a D := by
  let η := δ/300
  let q := 1-δ/3
  have hp : 0 < η := by unfold η; positivity
  have hq : 0 < q := by unfold q; linarith only [hd]
  have ht := tendsto_rpow_atTop hp
  have hs := tendsto_rpow_atTop (show 0 < q - η*2 by unfold q η; linarith only [hd])
  have he := (tendsto_exp_mul_div_rpow_atTop (4/η) (1/2) (by norm_num)).comp ht
  have hk := (tendsto_pow_atTop (n := 31) (by decide : 31 ≠ (0 : ℕ))).comp ht
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop hq).eventually_ge_atTop 2,
    ht.eventually_ge_atTop 1,hs.eventually_ge_atTop (64/a),he.eventually_ge_atTop 8,
    hk.eventually_ge_atTop (Cylinder.Cuts.constant/a^2),eventually_ge_atTop (2*coefficient D),
    ht.eventually_ge_atTop ((4*D)^2/(a/64)^3)] with x hx hl hr h₁ h₂ h₃ h₄ h₅
  have hx' := zero_lt_one.trans_le hx
  refine ⟨hl,hr,?_,?_,?_,?_,h₄,h₅⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [hd] : δ/300 ≤ 1)).trans_eq
      (Real.rpow_one _)
  · change 64/a ≤ x^(q-η*2) at h₁
    rw [Real.rpow_sub hx',Real.rpow_mul hx'.le,Real.rpow_ofNat,
      div_le_div_iff₀ ha (by positivity)] at h₁
    change (x^η)^2 ≤ a*x^q/64
    linarith only [h₁]
  · change 8 ≤ Real.exp (1/2 * x^η) / (x^η)^(4/η) at h₂
    rw [← Real.rpow_mul hx'.le,show η*(4/η) = 4 by field_simp,Real.rpow_ofNat,
      le_div_iff₀ (by positivity),one_div,inv_mul_eq_div] at h₂
    exact h₂
  · change Cylinder.Cuts.constant/a^2 ≤ (x^η)^31 at h₃
    rw [div_le_iff₀ (by positivity),mul_comm] at h₃
    exact h₃

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
