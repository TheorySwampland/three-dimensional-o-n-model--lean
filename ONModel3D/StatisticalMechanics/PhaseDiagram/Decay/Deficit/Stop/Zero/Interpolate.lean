module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Estimate

/-! Combining the width gain and the summable decay, positive/pinch.md (2).
Both orders leave at least one twentieth of a power in the diameter scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open Finset

variable {x C w u q ρ a b θ μ τ : ℝ}

private theorem interpolate (hx : 0 ≤ x) (hC : 0 < C) (hw : 0 < w) (hw' : w ≤ 1)
    (hu : 0 < u) (hq : 1 ≤ q) (hθ : 1/10 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : x ≤ C * w^(1/100:ℝ) * q^a) (h₂ : x ≤ C * u^μ * q^b)
    (he : a*θ + b*(1-θ) ≤ -(1/20)) (hm : μ*(1-θ) = τ) :
    x ≤ C * w^(1/1000:ℝ) * u^τ * q^(-(1/20):ℝ) := by
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have ht : 0 ≤ θ := by linarith
  have he' : 0 ≤ 1-θ := sub_nonneg.mpr hθ'
  have hw₁ : w^(1/100*θ) ≤ w^(1/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hw hw' (by linarith)
  have hq₁ := Real.rpow_le_rpow_of_exponent_le hq he
  have one (z : ℝ) (hz : 0 ≤ z) : z^θ * z^(1-θ) = z := by
    rw [← Real.rpow_add_of_nonneg hz ht he', add_sub_cancel, Real.rpow_one]
  calc x = x^θ * x^(1-θ) := (one x hx).symm
    _ ≤ (C * w^(1/100:ℝ) * q^a)^θ * (C * u^μ * q^b)^(1-θ) :=
        mul_le_mul (Real.rpow_le_rpow hx h₁ ht) (Real.rpow_le_rpow hx h₂ he')
          (by positivity) (by positivity)
    _ = C * w^(1/100*θ) * u^τ * q^(a*θ + b*(1-θ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hw.le, ← Real.rpow_mul hu.le, hm, Real.rpow_add hq',
          Real.rpow_mul hq'.le, Real.rpow_mul hq'.le]
        linear_combination w^(1/100*θ) * u^τ * (q^a)^θ * (q^b)^(1-θ) * one C hC.le
    _ ≤ _ := by gcongr

theorem cubic_le (hx : 0 ≤ x) (hC : 0 < C) (hw : 0 < w) (hw' : w ≤ 1)
    (hu : 0 < u) (hq : 1 ≤ q) (hρ : ρ ≤ 1.0001)
    (h₁ : x ≤ C * w^(1/100:ℝ) * q^decay ρ 3) (h₂ : x ≤ C * u^(1/2:ℝ) * q^power ρ 3) :
    x ≤ C * w^(1/1000:ℝ) * u^(9/20:ℝ) * q^(-(1/20):ℝ) := by
  refine interpolate (θ := 1/10) hx hC hw hw' hu hq le_rfl (by norm_num) h₁ h₂ ?_ (by norm_num)
  unfold decay power
  push_cast
  linarith

theorem quadratic_le (hx : 0 ≤ x) (hC : 0 < C) (hw : 0 < w) (hw' : w ≤ 1)
    (hu : 0 < u) (hq : 1 ≤ q) (hρ : ρ ≤ 1.0001)
    (h₁ : x ≤ C * w^(1/100:ℝ) * q^decay ρ 2) (h₂ : x ≤ C * u^(1/4:ℝ) * q^power ρ 2) :
    x ≤ C * w^(1/1000:ℝ) * u^(1/32:ℝ) * q^(-(1/20):ℝ) := by
  refine interpolate (θ := 7/8) hx hC hw hw' hu hq (by norm_num) (by norm_num) h₁ h₂ ?_ (by norm_num)
  unfold decay power
  push_cast
  linarith

theorem sum_diameter {F : ℕ → ℝ} {R : ℕ} {G : ℝ}
    (hG : ∑ k ∈ range (Nat.log 2 R + 1), ((2:ℝ)^k)^(-(1/20):ℝ) ≤ G)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hu : 0 ≤ u)
    (h : ∀ k ≤ Nat.log 2 R, F k ≤ C * w^(1/1000:ℝ) * u^τ * ((2:ℝ)^k)^(-(1/20):ℝ)) :
    ∑ k ∈ range (Nat.log 2 R + 1), F k ≤ C * G * w^(1/1000:ℝ) * u^τ := by
  refine (sum_le_sum fun k hk => h k (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
