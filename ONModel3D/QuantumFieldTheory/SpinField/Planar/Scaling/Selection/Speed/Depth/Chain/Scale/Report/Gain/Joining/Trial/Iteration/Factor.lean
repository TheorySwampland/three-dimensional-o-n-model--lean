module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Transfer
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Choose one cutoff increment to absorb the spatial growth at all levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Filter
open Real (exp)
open scoped Topology

variable {K K₀ C c c₀ d : ℝ} {k k₀ L R B D : ℕ}

def factor (k : ℕ) (c : ℝ) (L R : ℕ) : ℝ := (1+(R:ℝ))^k * exp (-(c*L))

theorem factor_pos (k : ℕ) (c : ℝ) (L R : ℕ) : 0 < factor k c L R := by
  unfold factor
  positivity

theorem factor_mono (hk : k₀ ≤ k) (hd : d ≤ c₀) :
    factor k₀ c₀ L R ≤ factor k d L R :=
  mul_le_mul (pow_le_pow_right₀ (by simp) hk)
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg L))))
      (Real.exp_pos _).le (by positivity)

theorem factor_space (hb : 1 ≤ B) :
    factor k c L (B*R) ≤ (B:ℝ)^k * factor k c L R := by
  unfold factor
  rw [Nat.cast_mul,← mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add (by exact_mod_cast hb) le_rfl

theorem factor_first (hL : 16 ≤ L) (hk : k₀ ≤ k) (hd : 0 < d) (hc : 5*d ≤ c₀) :
    factor k₀ c₀ (L/4) (2*1*R) ≤ (2:ℝ)^k * factor k d L R := by
  have ht : (L:ℝ) ≤ 5*((L/4:ℕ):ℝ) := by exact_mod_cast (Radius.first hL).length.1
  have he : d*(L:ℝ) ≤ c₀*((L/4:ℕ):ℝ) := by
    refine (mul_le_mul_of_nonneg_left ht hd.le).trans ?_
    rw [← mul_assoc,mul_comm d 5]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have ha : factor k₀ c₀ (L/4) (2*R) ≤ factor k d L (2*R) :=
    mul_le_mul (pow_le_pow_right₀ (by simp) hk) (Real.exp_le_exp.mpr (neg_le_neg he))
      (Real.exp_pos _).le (by positivity)
  simpa only [mul_one,Nat.cast_ofNat] using ha.trans (factor_space (by decide : 1 ≤ 2))

theorem factor_later (hb : 3 ≤ B) :
    factor k d (L+D) (2*B*R) ≤
    (((2*B:ℕ):ℝ)^k*exp (-(d*D))) * factor k d L R := by
  refine (factor_space (by omega : 1 ≤ 2*B)).trans_eq ?_
  unfold factor
  rw [Nat.cast_add,mul_add,neg_add,Real.exp_add]
  ring

/-- A fixed additive increment of the cutoff suffices for every level. -/
theorem choose_increment (B k : ℕ) (hd : 0 < d) :
    ∃ D : ℕ, 2*(((2*B:ℕ):ℝ)^k*exp (-(d*D))) ≤ 1/2 := by
  have ht : Tendsto (fun t : ℕ => d*(t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hd
  have hv : Tendsto (fun t : ℕ => 2*(((2*B:ℕ):ℝ)^k*exp (-(d*t)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul
      (((2*B:ℕ):ℝ)^k)).const_mul 2
  exact ((hv.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).mono fun _ he => he.le).exists

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
