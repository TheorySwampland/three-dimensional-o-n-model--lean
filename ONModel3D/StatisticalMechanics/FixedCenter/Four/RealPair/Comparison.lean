module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Average
import Mathlib.Tactic

/-! The two independent sign groups give positivity of mixed real
pairs. A further bounded, sign-invariant multiplier may be dropped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {r : V → ℝ}

theorem pair_nonneg (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hb : ∀ i, h i b = 0) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (hgb : Blind b g)
    (i k : V) (r : V → ℝ) :
    0 ≤ shell J h (fun y => y i b * y k b * g y) r := by
  rw [shell_pair_eq hb hc hgb, shell, total]
  exact mul_nonneg (radius_nonneg r) (integral_nonneg (fun σ =>
    mul_nonneg (mul_nonneg (factor_nonneg hJ hJ0 b i k _) (hg _)) (Real.exp_pos _).le))

theorem mixed_nonneg (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hb : ∀ i, h i b = 0) (hd : ∀ i, h i d = 0) (hbd : b ≠ d)
    (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (hgb : Blind b g) (hgd : Blind d g)
    (i k j l : V) (r : V → ℝ) :
    0 ≤ shell J h (fun y => y i b * y k b * (y j d * y l d) * g y) r := by
  have hc' : Continuous fun y : V → SpinSpace N => y j d * y l d * g y := by fun_prop
  have hgb' : Blind b fun y => y j d * y l d * g y := by
    intro ε y
    simp only [flip_ne _ _ _ hbd.symm, hgb ε y]
  simp_rw [mul_assoc (a := _ * _)]
  rw [shell_pair_eq hb hc' hgb']
  have he (y : V → SpinSpace N) : factor J b i k y * (y j d * y l d * g y) =
      y j d * y l d * (factor J b i k y * g y) := by ring
  simp only [he]
  exact pair_nonneg hJ hJ0 hd ((continuous_factor J b i k).mul hc)
    (fun y => mul_nonneg (factor_nonneg hJ hJ0 b i k y) (hg y))
    (fun ε y => by simp only [Pi.mul_apply, factor_blind hbd i k ε y, hgd ε y]) j l r

theorem pair_mul_le (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hb : ∀ i, h i b = 0) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (hgb : Blind b g)
    (i k : V) {f : (V → SpinSpace N) → ℝ} (hf : Continuous f) (hfb : Blind b f)
    (hle : ∀ σ, f (joined (r, σ)) ≤ 1) :
    shell J h (fun y => y i b * y k b * (f y * g y)) r ≤
      shell J h (fun y => y i b * y k b * g y) r := by
  have hbg : Blind b fun y => f y * g y := fun ε y => by simp only [hfb ε y, hgb ε y]
  rw [shell_pair_eq (g := fun y => f y * g y) hb (hf.mul hc) hbg, shell_pair_eq hb hc hgb, shell, shell, total, total]
  have hF := continuous_factor J b i k
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_total (hF.mul (hf.mul hc)) r)
    (integrable_total (hF.mul hc) r) fun σ => ?_) (radius_nonneg r)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hg _) (hle σ)) (factor_nonneg hJ hJ0 b i k _)) (Real.exp_pos _).le

omit [Fintype V] [DecidableEq V] in
theorem coord_unit (hr : ∀ v, 0 ≤ r v) (h1 : ∀ v, r v ≤ 1)
    (σ : V → Spin N) (i j : V) (d : Fin N) :
    joined (r, σ) i d * joined (r, σ) j d ≤ 1 := by
  have hx (v : V) : |joined (r, σ) v d| ≤ 1 := by
    have hh := PiLp.norm_apply_le (joined (r, σ) v) d
    rw [Real.norm_eq_abs, norm_joined, abs_of_nonneg (hr v)] at hh
    exact hh.trans (h1 v)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hx i)).trans (hx j)

theorem mixed_le (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hb : ∀ i, h i b = 0) (hbd : b ≠ d) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y)
    (hgb : Blind b g) (i k j l : V) (hr : ∀ v, 0 ≤ r v) (h1 : ∀ v, r v ≤ 1) :
    shell J h (fun y => y i b * y k b * (y j d * y l d) * g y) r ≤
      shell J h (fun y => y i b * y k b * g y) r := by
  have hf : Continuous fun y : V → SpinSpace N => y j d * y l d := by fun_prop
  have hfb : Blind b fun y => y j d * y l d := fun ε y => by
    simp only [flip_ne _ _ _ hbd.symm]
  simp_rw [mul_assoc (a := _ * _) (b := _ * _)]
  exact pair_mul_le hJ hJ0 hb hc hg hgb i k hf hfb fun σ => coord_unit hr h1 σ j l d

theorem square_le (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hb : ∀ i, h i b = 0) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y) (hgb : Blind b g)
    (i j k : V) (hr : ∀ v, 0 ≤ r v) (h1 : ∀ v, r v ≤ 1) :
    shell J h (fun y => (y i b) ^ 2 * y j b * y k b * g y) r ≤
      shell J h (fun y => y j b * y k b * g y) r := by
  have hf : Continuous fun y : V → SpinSpace N => (y i b) ^ 2 := by fun_prop
  have he (y : V → SpinSpace N) : (y i b) ^ 2 * y j b * y k b * g y =
      y j b * y k b * ((y i b) ^ 2 * g y) := by ring
  simp only [he]
  exact pair_mul_le hJ hJ0 hb hc hg hgb j k hf (fun ε y => flip_sq b ε y i)
    fun σ => by rw [sq]; exact coord_unit hr h1 σ i i b

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
