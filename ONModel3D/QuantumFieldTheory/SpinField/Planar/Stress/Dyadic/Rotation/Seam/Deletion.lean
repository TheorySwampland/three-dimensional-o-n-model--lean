module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Sampled

/-! # Absorbing the high-energy deletion at the lattice nodes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real

namespace SampleReady
variable {N R C : ℝ} {n : ℕ} {μ : ℝ} (h : SampleReady C N R)
include h

theorem heat_margin (hn : (n:ℝ) ≤ 2*N) :
    1 + n + n * (log R * 2) + R^(1/2:ℝ) ≤
      R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ)) := by
  have hr := h.rpos
  have ht : 64*((n:ℝ)+1) ≤ log R := by
    linarith only [h.log_lower,hn,h.large,le_self_pow₀ h.npos (by decide : (18:ℕ) ≠ 0)]
  have hu : 1 + 8*((n:ℝ)+1) ≤ R^(1/8:ℝ) := by
    rw [rpow_def_of_pos hr]
    linarith only [ht, add_one_le_exp (log R*(1/8))]
  have hv : 1+log R/2 ≤ R^(1/2:ℝ) := by
    rw [rpow_def_of_pos hr]
    linarith only [add_one_le_exp (log R*(1/2))]
  have he : R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ)) = R^(1/2:ℝ)*R^(1/8:ℝ) := by
    rw [mul_comm R, ← rpow_add_one hr.ne', ← rpow_add hr, ← rpow_add hr]
    norm_num
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (show 0 ≤ R^(1/2:ℝ) by positivity))
  have hlog := log_nonneg h.one_le
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 8*((n:ℝ)+1)),
    Nat.cast_nonneg (α := ℝ) n, hlog, mul_nonneg (Nat.cast_nonneg n) hlog]

theorem grid_bound (hn : (n:ℝ) ≤ 2*N) (hm : 0 ≤ μ) (hμ : μ ≤ R^2) :
    (n:ℝ)*μ^n*exp (-(R * R^(-(1/8:ℝ)) * R^(-(1/4:ℝ)))) ≤
      exp (-(R^(1/2:ℝ)))/2 := by
  have h₁ : μ^n ≤ exp (n*(log R*2)) := by
    rw [exp_natCast_mul, exp_mul, exp_log h.rpos, rpow_two]
    exact pow_le_pow_left₀ hm hμ _
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  have h₂ : (n:ℝ) ≤ exp n := by linarith only [add_one_le_exp n]
  have h₃ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h₂ h₁ (pow_nonneg hm n) (exp_pos _).le) (exp_pos _).le)
      h₃ (by norm_num) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [h.heat_margin hn]

end SampleReady

variable {N R C : ℝ} {n : ℕ} {μ : ℝ} {ι : Type} [Fintype ι]
    {X : ι → ℝ} {Y : (ι → ℤ) → ℂ} {g : (ι → ℂ) → ℂ}

theorem Sampled.fits (h : Sampled N R X Y g C n μ) (hs : SampleReady C N R) :
    Fits N R X Y (g (fun i => (X i:ℂ))) := by
  refine ⟨g,h.holo,rfl,?_,?_⟩
  · exact fun z hz => (h.bound z hz).trans hs.fit_bound
  · exact fun p hp => (h.grid p hp).trans (hs.grid_bound h.order h.mu_pos h.mu_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
