module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local high-difference condition stable under subtraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference


open Set Filter
open scoped Topology

variable {f g : ℝ → ℝ} {a b ε u : ℝ} {n k : ℕ}

def line (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ := fun i => f (a+(i:ℝ)*b)

def Rapid (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 u, ∀ᶠ n : ℕ in atTop, ∀ a b : ℝ,
    (∀ i ≤ 4*n, a+(i:ℝ)*b ∈ U) → ∀ k ∈ Icc (2*n) (4*n),
    |(fwdDiff (1:ℕ))^[k] (line f a b) 0| ≤ ε^n

theorem Rapid.sub (hf : Rapid f u) (hg : Rapid g u) : Rapid (f-g) u := by
  intro ε hε
  obtain ⟨U,hU,hu⟩ := hf _ (half_pos hε)
  obtain ⟨V,hV,hv⟩ := hg _ (half_pos hε)
  refine ⟨_,inter_mem hU hV,?_⟩
  filter_upwards [hu,hv,eventually_ge_atTop 1] with n hn hm h a b hi k hk
  have ha := hn a b (fun i h => (hi i h).1) k hk
  have hb := hm a b (fun i h => (hi i h).2) k hk
  have he : (fwdDiff (1:ℕ))^[k] (line (f-g) a b) =
      (fwdDiff (1:ℕ))^[k] (line f a b) - (fwdDiff (1:ℕ))^[k] (line g a b) := by
    rw [show line (f-g) a b = line f a b - line g a b from rfl]
    simpa only [fwdDiff_aux.coe_fwdDiffₗ_pow] using
      map_sub (fwdDiff_aux.fwdDiffₗ ℕ ℝ 1 ^ k) (line f a b) (line g a b)
  rw [he,Pi.sub_apply]
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans ?_)
  rw [← two_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by positivity)

theorem analytic (hf : AnalyticAt ℝ f u) : Rapid f u := by
  intro ε hε
  let t := min (ε/16) (1/2)
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by unfold t; positivity,(min_le_right ..).trans_lt (by norm_num)⟩
  obtain ⟨U,hU,hu⟩ := model hf ht
  refine ⟨_,hU,?_⟩
  filter_upwards [hu] with n hn a b hi k hk
  obtain ⟨y,hy,he⟩ := hn a b hi
  have hh := replacement (line f a b) y (m := 0) he hy (show n ≤ k by have := hk.1; omega)
    (by simpa using hk.2)
  rw [Real.norm_eq_abs] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk.2) (pow_nonneg ht.1.le _)).trans ?_)
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) ht.1.le)
    (by linarith only [show t ≤ ε/16 from min_le_left ..]) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Difference
end
