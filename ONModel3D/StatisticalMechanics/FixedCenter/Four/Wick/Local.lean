module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Control

/-! A marked line through the unit shell uses only radii in the unit box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Finset Function MeasureTheory Filter Stiffness Stiffness.Predict Large.Wick Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace Topology

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
  {J : V → V → ℝ} {h : V → SpinSpace N} {B : V → Matrix (Fin N) (Fin N) ℝ}

variable {d : V → ℝ} {τ : Type} [Fintype τ] [DecidableEq τ]
  {G : V × Fin N → V × Fin N → ℝ}

variable {f g : (V → SpinSpace N) → ℝ}

theorem through_mono_of_mass (hJ : ∀ x y, 0 ≤ J x y) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ r : V → ℝ, (∀ i, |r i| ≤ 1) → mass J h f r ≤ mass J h g r) (i j : V) :
    through J h f i j 1 ≤ through J h g i j 1 := by
  let p := Mark.pin (mass J h f) j
  let q := Mark.pin (mass J h g) j
  have cp : ∀ x, Continuous (p x) := continuous_source hf j
  have cq : ∀ x, Continuous (q x) := continuous_source hg j
  have hle (n : ℕ) (x : V) (r : V → ℝ) (hr : ∀ v, |r v| ≤ 1) :
      walk J p n x r ≤ walk J q n x r := by
    induction n generalizing x r with
    | zero =>
      refine sweep_mono_of_le (cp x) (cq x) x r fun t ht => ?_
      simp only [p,q,Mark.pin]
      split
      · exact hfg _ fun v => (abs_update_le ht v).trans (hr v)
      · exact le_rfl
    | succ n ih =>
      have hc {k : V → (V → ℝ) → ℝ} (hk : ∀ i, Continuous (k i)) :
          Continuous fun a => ∑ y, J x y * walk J k n y a :=
        continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_walk hk n y)
      refine sweep_mono_of_le (hc cp) (hc cq) x r fun t ht =>
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (ih y _ fun v => (abs_update_le ht v).trans (hr v)) (hJ x y)
  exact (summable_walk cp i 1).tsum_le_tsum (fun n => hle n i 1 (by simp))
    (summable_walk cq i 1)

theorem through_mono (hJ : ∀ x y, 0 ≤ J x y) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, ‖y‖ ≤ 1 → f y ≤ g y) (i j : V) :
    through J h f i j 1 ≤ through J h g i j 1 := by
  refine through_mono_of_mass hJ hf hg (fun r hr => mul_le_mul_of_nonneg_left
    (integral_mono (integrable_total hf r) (integrable_total hg r) fun σ =>
      mul_le_mul_of_nonneg_right (hfg _ ?_) (Real.exp_pos _).le) (radius_nonneg r)) i j
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => by rw [norm_joined]; exact hr x

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
