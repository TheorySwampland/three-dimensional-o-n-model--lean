module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Decay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A mode of the unit-time dilation is a mode at all radii.
The dyadic root argument follows UniqueCFT.Radial.Eigen. Continuity
is needed only against individual magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology RealInnerProductSpace NNReal

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t s p : ℝ}
    {E : Submodule ℝ (Space G Δ)} {x : Space G Δ}

open Real (exp exp_pos)

/-- A common eigenvector of all radial dilations. -/
def Mode (G : ScalarStressKernel 2 (Fin 2)) (Δ d : ℝ) (x : Space G Δ) : Prop :=
  ∀ t : ℝ, UnitRadius t → flow G Δ t x = t ^ d • x

theorem time_radius (ht : 0 ≤ t) : UnitRadius (exp (-t)) :=
  ⟨exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

variable {d : ℝ}

private theorem half (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : 0 ≤ t) (h : flow G Δ (exp (-t)) x = exp (-t * d) • x) :
    flow G Δ (exp (-(t/2))) x = exp (-(t/2) * d) • x := by
  have he := time_radius (div_nonneg ht zero_le_two)
  let A := flow G Δ (exp (-(t/2)))
  let b := exp (-(t/2) * d)
  have h₁ : A (A x) = (b * b) • x := by
    unfold A b
    rw [flow_mul hc hb he he, ← Real.exp_add, ← Real.exp_add,
      show -(t/2) + -(t/2) = -t by ring,
      show -(t/2) * d + -(t/2) * d = -t * d by ring, h]
  let y := A x - b • x
  have h₂ : A y = (-b) • y := by
    unfold y
    rw [map_sub, h₁, map_smul, mul_smul, neg_smul, smul_sub, neg_sub]
  apply sub_eq_zero.mp
  by_contra hn
  have hy : y ≠ 0 := hn
  have hp : 0 ≤ ⟪y, A y⟫ := flow_nonneg hc hb he _
  rw [h₂, real_inner_smul_right, real_inner_self_eq_norm_sq] at hp
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _))
    (sq_pos_of_pos (norm_pos_iff.mpr hy))).not_ge hp

private theorem dyadic (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : flow G Δ (exp (-1)) x = exp (-d) • x) (n m : ℕ) :
    flow G Δ (exp (-((m : ℝ) / 2^n))) x = exp (-((m : ℝ) / 2^n) * d) • x := by
  have hu (k : ℕ) : flow G Δ (exp (-(1 / 2^k))) x = exp (-(1 / 2^k) * d) • x := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ, div_mul_eq_div_div]
      exact half hc hb (by positivity) ih
  induction m with
  | zero => simp [flow_one hc hb]
  | succ m ih =>
    have h₁ := time_radius (by positivity : 0 ≤ (m : ℝ) / 2 ^ n)
    have h₂ := time_radius (by positivity : 0 ≤ (1 : ℝ) / 2 ^ n)
    rw [Nat.cast_succ, add_div, neg_add, Real.exp_add,
      ← flow_mul hc hb h₁ h₂, hu, map_smul, ih, smul_smul, ← Real.exp_add]
    congr 2
    ring

private theorem word_ext {z : Space G Δ} (he : ∀ y : Word,
    ⟪x, vector G Δ y⟫ = ⟪z, vector G Δ y⟫) : x = z := by
  apply inner_lift_ext
  intro p
  rw [← lin_vector, lin_combine, combine, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [real_inner_smul_right,
    real_inner_smul_right, he]

theorem at_time (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : flow G Δ (exp (-1)) x = exp (-d) • x) (ht : 0 ≤ t) :
    flow G Δ (exp (-t)) x = exp (-t * d) • x := by
  let q : ℕ → ℝ := fun n => (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n
  have hq : Tendsto q atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  apply word_ext
  intro w
  have h₀ := time_radius ht
  rw [flow_symm hc hb h₀, flow_vector hc hb h₀, orbit]
  have hl := (scaled_continuous hc w.label w.good h₀.1 h₀.2).tendsto.comp ((Real.continuous_exp.tendsto _).comp hq.neg)
  have hr : Tendsto (fun n => exp (-q n * d) • x) atTop (𝓝 (exp (-t * d) • x)) :=
    ((Real.continuous_exp.tendsto _).comp (hq.neg.mul_const d)).smul tendsto_const_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.inner hl) (hr.inner tendsto_const_nhds) ?_
  refine Eventually.of_forall fun n => ?_
  change ⟪x, orbit G Δ (exp (-q n)) w⟫ = ⟪exp (-q n * d) • x, vector G Δ w⟫
  have hp := time_radius (show 0 ≤ q n by unfold q; positivity)
  rw [← flow_vector hc hb hp, ← flow_symm hc hb hp]
  exact congrArg (fun z => ⟪z, vector G Δ w⟫) (dyadic hc hb h n ⌊t * 2 ^ n⌋₊)

theorem mode_of_one (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (h : flow G Δ (exp (-1)) x = exp (-d) • x) : Mode G Δ d x := by
  intro s hs
  have ht := at_time hc hb h (neg_nonneg.mpr (Real.log_nonpos hs.1.le hs.2))
  rw [neg_neg, Real.exp_log hs.1, ← Real.rpow_def_of_pos hs.1] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
