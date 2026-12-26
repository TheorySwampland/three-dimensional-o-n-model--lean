module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Density
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Leaf
import Mathlib.Tactic

/-! At a pendant the additional diagonal pair on a distinct axis
retains a fixed fraction of the marked pair, center/weaker.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {r : V → ℝ}

def constant (N : ℕ+) : ℝ := Real.exp (-10) / (3 * ((N : ℕ) : ℝ) ^ 2)

theorem constant_pos (N : ℕ+) : 0 < constant N := by
  unfold constant
  positivity

theorem resample_bound (hbd : b ≠ d) (i : V) {F : (V → Spin N) → ℝ}
    (hc : Continuous F) (hp : ∀ σ, 0 ≤ F σ) (u : ℝ)
    (hcomp : ∀ σ, ∀ t : Spin N, t.val b ^ 2 * F σ ≤ u * F (update σ i t)) :
    1 / (3 * ((N : ℕ) : ℝ) ^ 2) * (∫ σ, F σ ∂prior V N) ≤
      u * ∫ σ, (σ i).val d ^ 2 * F σ ∂prior V N := by
  let G (σ : V → Spin N) := u * ((σ i).val d ^ 2 * F σ)
  have hG : Continuous G := by unfold G; fun_prop
  have hi : Continuous fun σ : V → Spin N => ∫ t, G (update σ i t) ∂sphereLaw N := by
    have hh : Continuous fun p : (V → Spin N) × Spin N => G (update p.1 i p.2) :=
      hG.comp (continuous_fst.update i continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := sphereLaw N) (s := Set.univ)
        (f := fun σ t => G (update σ i t)) hh isCompact_univ
  rw [← integral_const_mul, ← integral_const_mul, Moderate.Compare.integral_site i hG]
  refine integral_mono ((Sign.integrable_of_continuous hc).const_mul _)
    (Sign.integrable_of_continuous hi) fun σ => ?_
  refine (mul_le_mul_of_nonneg_right (sphere_mixed hbd) (hp σ)).trans ?_
  rw [← integral_mul_const]
  have hv : Continuous fun t : Spin N => (t.val b ^ 2 * t.val d ^ 2) * F σ := by fun_prop
  refine integral_mono (Moderate.Site.sphere_integrable hv)
    (Moderate.Site.sphere_integrable (hG.comp (continuous_const.update i continuous_id))) fun t => ?_
  simp only [G, update_self]
  nlinarith only [mul_le_mul_of_nonneg_left (hcomp σ t) (sq_nonneg (t.val d))]

theorem diagonal_extra (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hb : ∀ v, h v b = 0) (hbd : b ≠ d) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y)
    (hgb : Blind b g) (i k x : V) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1) (A : ℝ)
    (hcomp : ∀ σ : V → Spin N, ∀ t : Spin N,
      g (fun v => (σ v).val) ≤ Real.exp (2 + A) * g (fun v => (update σ i t v).val)) :
    constant N * Real.exp (-A) * shell J h (fun y => y i b * y k b * g y) 1 ≤
      shell J h (fun y => y i b * y k b * (y i d) ^ 2 * g y) 1 := by
  rw [shell_one hb hc hgb, shell_one_sq hb hbd hc hgb]
  have ht := resample_bound hbd i (continuous_density J h b i k hc)
    (density_nonneg hJ hJ0 hg i k) (Real.exp (10 + A))
    fun σ t => density_change hJ hJ0 hg i k x hix hj hh b A σ t (hcomp σ t)
  have he : constant N * Real.exp (-A) =
      (Real.exp (10 + A))⁻¹ * (1 / (3 * ((N : ℕ) : ℝ) ^ 2)) := by
    rw [constant, ← Real.exp_neg, show -(10 + A) = -10 + -A by ring, Real.exp_add]
    ring
  rw [he, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact ht

theorem diagonal (hJ : ∀ u v, J u v = J v u) (hJ0 : ∀ u v, 0 ≤ J u v)
    (hb : ∀ v, h v b = 0) (hbd : b ≠ d) (hc : Continuous g) (hg : ∀ y, 0 ≤ g y)
    (hgb : Blind b g) (i k x : V) (hix : i ≠ x)
    (hj : ∀ v, J i v = if v = x then 1 else 0) (hh : ‖h i‖ ≤ 1)
    (hcomp : ∀ σ : V → Spin N, ∀ t : Spin N,
      g (fun v => (σ v).val) ≤ Real.exp 2 * g (fun v => (update σ i t v).val)) :
    constant N * shell J h (fun y => y i b * y k b * g y) 1 ≤
      shell J h (fun y => y i b * y k b * (y i d) ^ 2 * g y) 1 := by
  simpa using diagonal_extra hJ hJ0 hb hbd hc hg hgb i k x hix hj hh 0 (by simpa only [add_zero] using hcomp)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
