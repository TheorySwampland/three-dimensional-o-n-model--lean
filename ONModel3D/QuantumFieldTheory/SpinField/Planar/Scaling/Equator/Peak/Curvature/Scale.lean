module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The scale governing lattice errors uses the full exponent, twice
the one in the smoothing allowance. On moving-rate sequences any fixed
exponential error remains exponentially small after division by the
squared amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

open Selection.Speed Filter Real
open scoped Topology

def scale (β L R t : ℝ) : ℝ := min (t ^ (β + β)) (min (t - L) (R - t))

theorem tendsto_scale {β : ℝ} (hβ : 0 < β) {L R t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hl : Tendsto (fun i => t i - L i) atTop atTop)
    (hr : Tendsto (fun i => R i - t i) atTop atTop) :
    Tendsto (fun i => scale β (L i) (R i) (t i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro u
  have hp := (tendsto_rpow_atTop (add_pos hβ hβ)).comp ht
  filter_upwards [hp.eventually_ge_atTop u, hl.eventually_ge_atTop u,
    hr.eventually_ge_atTop u] with i hi ha hb
  exact le_min hi (le_min ha hb)

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {F O : Set X} {m : X → ℝ}
  {b : ℝ → ℝ} {t₀ δ : ℝ} {E : Correction Y F O m b t₀} {x : ℕ → Sample}

/-- Actual interior scale, evaluated at the start of the step. -/
def atStep (E : Correction Y F O m b t₀) (x : Sample) : ℝ :=
  scale E.β x.L x.R x.j

theorem tendsto_atStep (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) :
    Tendsto (fun i => atStep E (x i)) atTop atTop := by
  refine tendsto_scale E.power (t := fun i => ((x i).j : ℝ))
    (L := fun i => (x i).L) (R := fun i => (x i).R)
    (tendsto_atTop_mono (fun i => (h i).depth_le) ht) ?_ ?_
  · exact tendsto_atTop_mono (fun i =>
      (min_le_right _ _).trans (min_le_left _ _)) ht
  · exact tendsto_atTop_mono (fun i =>
      (min_le_right _ _).trans ((min_le_right _ _).trans
        (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ (x i).j)) _))) ht

private theorem allowance (hδ : 0 < δ) {z : Sample} (hv : Sample.Valid E z)
    (hj : 0 < (z.j : ℝ)) (hp : 1 / δ ≤ (z.j : ℝ) ^ E.β)
    (hl : 0 ≤ (z.j : ℝ) - z.L) (hr : 0 ≤ z.R - z.j) (hν : z.ν ≤ δ) :
    exp (-(δ * atStep E z)) ≤ Sample.size E z := by
  apply le_trans _ (le_add_of_nonneg_left (exponential_nonneg hv.1.1.le E.nonneg E.bound z.j))
  change exp _ ≤ error E.β _ + boundary z.ν z.L z.R z.j
  unfold atStep scale
  rcases le_total ((z.j : ℝ) ^ (E.β + E.β)) (min ((z.j : ℝ) - z.L) (z.R - z.j)) with h | h
  · rw [min_eq_left h]
    apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [error, exp_le_exp, neg_le_neg_iff, Real.rpow_add hj, ← mul_assoc]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hj.le _) ((div_le_iff₀' hδ).mp hp)
  · rw [min_eq_right h]
    apply le_add_of_nonneg_of_le (error_pos _ _).le
    rw [boundary, exp_le_exp, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hν (le_min hl hr)

theorem eventual_allowance (hδ : 0 < δ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, exp (-(δ * atStep E (x i))) ≤ Sample.size E (x i) := by
  have hj : Tendsto (fun i => ((x i).j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (h i).depth_le) ht
  have hp := (tendsto_rpow_atTop E.power).comp hj
  filter_upwards [hj.eventually_gt_atTop 0, hp.eventually_ge_atTop (1 / δ),
    ht.eventually_ge_atTop 0, hν.eventually (ge_mem_nhds hδ)] with i hi hi' hdepth hν'
  obtain ⟨hl, hr⟩ := le_min_iff.mp (le_min_iff.mp hdepth).2
  exact allowance hδ (h i) hi hi' hl
    (hr.trans (sub_le_sub_left (Nat.cast_le.mpr (Nat.le_succ _)) _)) hν'

theorem eventual_error (hδ : 0 < δ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, exp (-(δ * atStep E (x i))) / Sample.size E (x i) ^ 2 ≤
      exp (-(δ / 2 * atStep E (x i))) := by
  filter_upwards [eventual_allowance (show 0 < δ / 4 by positivity) h ht hν] with i hi
  rw [div_le_iff₀ (pow_pos (h i).size_pos 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hi 2) (exp_pos _).le)
  rw [sq, ← exp_add, ← exp_add, exp_le_exp]
  exact le_of_eq (by ring)

theorem tendsto_error (hδ : 0 < δ) (h : ∀ i, Sample.Valid E (x i))
    (ht : Tendsto (Sample.depth ∘ x) atTop atTop) (hν : Tendsto (Sample.ν ∘ x) atTop (𝓝 0)) :
    Tendsto (fun i => exp (-(δ * atStep E (x i))) / Sample.size E (x i) ^ 2) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atStep h ht).const_mul_atTop (half_pos hδ)))
    (Eventually.of_forall fun _ => div_nonneg (exp_pos _).le (sq_nonneg _))
    (eventual_error hδ h ht hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature
