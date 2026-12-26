module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Hold

/-! Finite sums of physical jumps and their interaction with the radius primitives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge.Sector (continuous_section update_nonneg update_le)

namespace Transfer

variable {V E : Type} [DecidableEq V]

/-- A positive translation of the radius table only enlarges the interval of integration. -/
theorem hold_shift (x : V) {F G : Reading V} {q a : V → ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hn : ∀ r, 0 ≤ r → 0 ≤ G r)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ G (r + a)) :
    hold x F q ≤ hold x G (q + a) := by
  let S (t : ℝ) := G (Function.update (q + a) x t)
  have hc : Continuous S := G.continuous.comp (continuous_section _ _)
  have h1 : hold x F q ≤ ∫ t in (0:ℝ)..q x, S (t + a x) := by
    refine intervalIntegral.integral_mono_on (hq x)
      ((F.continuous.comp (continuous_section _ _)).intervalIntegrable _ _)
      ((hc.comp (continuous_id.add continuous_const)).intervalIntegrable _ _) ?_
    intro t ht
    refine (h _ (update_nonneg hq x ht.1) (update_le q x ht.2)).trans_eq (congrArg G ?_)
    funext y
    by_cases he : y = x <;> simp [he]
  rw [intervalIntegral.integral_comp_add_right S, zero_add] at h1
  have hb : a x ≤ (q + a) x := le_add_of_nonneg_left (hq x)
  refine h1.trans (intervalIntegral.integral_mono_interval (ha x) hb le_rfl ?_
    (hc.intervalIntegrable _ _))
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
    hn _ (update_nonneg (add_nonneg hq ha) x ht.1.le)

variable [Fintype V] [Fintype E] (g : Bridge.Graph V E)

/-- One physical jump, without dividing out the partition function. -/
def step : (V → Reading V) →ₗ[ℝ] (V → Reading V) where
  toFun F x := ∑ y, g.jump x y • hold x (F y)
  map_add' F G := by
    funext x
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_comm _ c]

theorem step_apply (F : V → Reading V) (x : V) :
    step g F x = ∑ y, g.jump x y • hold x (F y) := rfl

theorem step_eval (F : V → Reading V) (x : V) (q : V → ℝ) :
    step g F x q = ∑ y, g.jump x y * hold x (F y) q := by
  simp only [step_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]

theorem step_mono {F G : V → Reading V} {q : V → ℝ} (hq : 0 ≤ q)
    (h : ∀ x r, 0 ≤ r → r ≤ q → F x r ≤ G x r) (x : V) :
    step g F x q ≤ step g G x q := by
  simp only [step_eval]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hold_mono x hq (h y)) (g.jump_nonneg x y)

/-- The sum of initial segments of fewer than n physical jumps. -/
def paths : ℕ → (V → Reading V) →ₗ[ℝ] (V → Reading V)
  | 0 => 0
  | n + 1 => LinearMap.id + (step g).comp (paths n)

@[simp] theorem paths_zero (F : V → Reading V) : paths g 0 F = 0 := rfl

theorem paths_succ (n : ℕ) (F : V → Reading V) :
    paths g (n+1) F = F + step g (paths g n F) := rfl

theorem paths_succ_right (n : ℕ) (F : V → Reading V) :
    paths g (n+1) F = F + paths g n (step g F) := by
  induction n with
  | zero => simp [paths_succ]
  | succ n ih =>
    rw [paths_succ g (n+1), ih, map_add, paths_succ g n (step g F)]

theorem paths_hold (n : ℕ) (F : V → Reading V) (x y : V) :
    paths g n (fun z => hold x (F z)) y = hold x (paths g n F y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    simp only [paths_succ, Pi.add_apply, step_apply, ih, map_add, map_sum, map_smul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun z _ =>
      congrArg (g.jump y z • ·) (hold_comm y x _))

end Transfer

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
