module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Scale

/-! The ordinary estimate can be requested at a smaller positive
exponent after fixing the degree. This absorbs the polynomial
loss of the Gram inverse at every retained depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Real
open Cut.Program (gain gain_one gain_power)
open scoped Topology
variable {k j : ℕ} {A K M B ε c : ℝ}

def fraction (k : ℕ) (ε : ℝ) := ε / (k+1:ℝ) / (k+1:ℝ)

theorem fraction_pos (k : ℕ) (he : 0 < ε) : 0 < fraction k ε := by
  unfold fraction
  positivity

theorem absorbed (hA : 1 ≤ A) (hM : 1 ≤ M) (he : 0 ≤ ε) (k j : ℕ) :
    let u := M * exp (fraction k ε * j)
    let v := (M + (M*A)^k * 8) * gain k j ε
    1 ≤ u ∧ u ≤ v ∧ (u*A)^k * 8 ≤ v := by
  have h₀ := zero_le_one.trans hM
  have h₁ := zero_le_one.trans hA
  have h₂ : 0 ≤ ε/(k+1:ℝ) := by positivity
  have hs : fraction k ε ≤ ε/(k+1:ℝ) := div_le_self h₂ (by simp)
  have hx : exp (fraction k ε * j) ≤ gain k j ε :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
  have hu : 1 ≤ exp (fraction k ε * j) := one_le_exp_iff.mpr (by unfold fraction; positivity)
  refine ⟨one_le_mul_of_one_le_of_one_le hM hu,
    mul_le_mul (le_add_of_nonneg_right (by positivity)) hx (exp_pos _).le (by positivity),?_⟩
  rw [mul_right_comm M,mul_pow,mul_right_comm]
  refine mul_le_mul (le_add_of_nonneg_left h₀) ?_ (by positivity) (by positivity)
  exact gain_power h₂ k j

theorem gain_room (hA : 1 ≤ A) (hM : 1 ≤ M) (hc : 0 < c) (k : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      let u := M * exp (fraction k (c/2) * j)
      1 ≤ u ∧ u ≤ gain k j c ∧ (u*A)^k * 8 ≤ gain k j c := by
  have hl := tendsto_natCast_atTop_atTop.const_mul_atTop
    (show 0 < c/2/(k+1:ℝ) by positivity)
  filter_upwards [(tendsto_exp_atTop.comp hl).eventually_ge_atTop (M + (M*A)^k * 8)]
    with j hj
  obtain ⟨h₁,h₂,h₃⟩ := absorbed hA hM (show 0 ≤ c/2 by positivity) k j
  have hg : (M + (M*A)^k * 8) * gain k j (c/2) ≤ gain k j c := by
    refine (mul_le_mul_of_nonneg_right hj (zero_le_one.trans
      (gain_one (by positivity : 0 ≤ c/2) k j))).trans_eq ?_
    change exp (c/2/(k+1:ℝ)*j) * _ = _
    rw [gain,gain,← exp_add]
    congr 1
    ring
  exact ⟨h₁,h₂.trans hg,h₃.trans hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
