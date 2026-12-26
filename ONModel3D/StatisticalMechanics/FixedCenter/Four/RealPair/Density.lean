module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Local
import Mathlib.Tactic

/-! The sign-averaged unit-shell density and its comparison when
resampling one pendant spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {r : V → ℝ}

/-- The unit-shell integrand after averaging the two marked legs over signs. -/
def density (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) (i k : V)
    (g : (V → SpinSpace N) → ℝ) (σ : V → Spin N) : ℝ :=
  let y := fun v => (σ v).val
  Wick.pair J i k (coord b y) * g y * Real.exp (body J h b y)

theorem continuous_density (J : V → V → ℝ) (h : V → SpinSpace N) (b : Fin N) (i k : V)
    (hc : Continuous g) : Continuous (density J h b i k g) := by
  have hy : Continuous fun σ : V → Spin N => fun v => (σ v).val := by fun_prop
  exact (((Wick.continuous_pair i k).comp ((continuous_coord b).comp hy)).mul (hc.comp hy)).mul
    ((continuous_body J h b).comp hy).rexp

theorem density_nonneg (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hg : ∀ y, 0 ≤ g y) (i k : V) (σ : V → Spin N) : 0 ≤ density J h b i k g σ :=
  mul_nonneg (mul_nonneg (Wick.pair_nonneg hJ hJ0 _ _ _) (hg _)) (Real.exp_pos _).le

theorem shell_one (hb : ∀ v, h v b = 0) (hc : Continuous g) (hgb : Blind b g) (i k : V) :
    shell J h (fun y => y i b * y k b * g y) 1 = ∫ σ, density J h b i k g σ ∂prior V N := by
  rw [shell_pair_eq hb hc hgb, shell, radius_one, one_mul, total]
  simp only [joined_one, factor_mul]
  rfl

theorem shell_one_sq (hb : ∀ v, h v b = 0) (hbd : b ≠ d) (hc : Continuous g) (hgb : Blind b g)
    (i k : V) :
    shell J h (fun y => y i b * y k b * (y i d) ^ 2 * g y) 1 =
      ∫ σ, (σ i).val d ^ 2 * density J h b i k g σ ∂prior V N := by
  have hc' : Continuous fun y : V → SpinSpace N => (y i d) ^ 2 * g y := by fun_prop
  have hgb' : Blind b fun y => (y i d) ^ 2 * g y :=
    fun ε y => by simp only [flip_ne _ _ _ hbd.symm, hgb ε y]
  simp_rw [mul_assoc (a := _ * _)]
  rw [shell_one hb hc' hgb']
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only [density]
  ring

theorem density_change (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hg : ∀ y, 0 ≤ g y) (i k x : V) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1)
    (b : Fin N) (A : ℝ) (σ : V → Spin N) (t : Spin N)
    (hcomp : g (fun v => (σ v).val) ≤ Real.exp (2 + A) *
      g (fun v => (update σ i t v).val)) :
    t.val b ^ 2 * density J h b i k g σ ≤ Real.exp (10 + A) * density J h b i k g (update σ i t) := by
  let y := fun v => (σ v).val
  let z := fun v => (update σ i t v).val
  have hy (v : V) : ‖y v‖ ≤ 1 := (norm_eq_of_mem_sphere (σ v)).le
  have hz (v : V) : ‖z v‖ ≤ 1 := (norm_eq_of_mem_sphere (update σ i t v)).le
  have he (v : V) (hv : v ≠ i) : y v = z v := by simp [y, z, hv]
  have hb : Real.exp (body J h b y) ≤ Real.exp 6 * Real.exp (body J h b z) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    exact body_change hJ hix hj hh hy hz he b
  have hp : t.val b ^ 2 * Wick.pair J i k (coord b y) ≤
      Real.exp 2 * Wick.pair J i k (coord b z) := by
    have ht : t.val b = coord b z i := by simp [coord, z]
    rw [ht]
    exact pair_change hJ hJ0 hix hj k
      (fun v => Moderate.Site.abs_spin_le (σ v) b)
      (fun v => Moderate.Site.abs_spin_le (update σ i t v) b)
      (fun v hv => by rw [coord, coord, he v hv])
  change t.val b ^ 2 * (Wick.pair J i k (coord b y) * g y * Real.exp (body J h b y)) ≤
    Real.exp (10 + A) * (Wick.pair J i k (coord b z) * g z * Real.exp (body J h b z))
  change g y ≤ _ * g z at hcomp
  have hpn := mul_nonneg (Real.exp_pos 2).le (Wick.pair_nonneg hJ hJ0 i k (coord b z))
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul (mul_le_mul hp hcomp (hg y) hpn) hb (Real.exp_pos _).le
    (mul_nonneg hpn (mul_nonneg (Real.exp_pos _).le (hg z)))).trans_eq ?_
  rw [show (10 : ℝ) + A = 2 + (2 + A) + 6 by ring, Real.exp_add (2 + (2 + A)) 6, Real.exp_add 2 (2 + A)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
