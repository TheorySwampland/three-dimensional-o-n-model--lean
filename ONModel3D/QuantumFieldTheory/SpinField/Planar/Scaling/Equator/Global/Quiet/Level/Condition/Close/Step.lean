module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Likelihood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Increase the exterior field in steps of bounded free variance.
The comparison uses the information of each intermediate ensemble. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Volume (Weight Config)
open LayerBridge.Exterior (read)
open LeeYang (projection continuous_projection)
open Turn (ensemble tilted integral_tilted)
open Moment (tilt tilt_law continuous_tilt)
open Sphere.Probe.Box (pair)

variable {Λ S D : Finset Site} {a b : ↥Λ → ℝ} {t K : ℝ}

theorem tilt_depends (a : ↥Λ → ℝ) (hd : ∀ i : ↥Λ, i.val ∉ D → b i = 0) :
    DependsOn (fun σ => Real.exp (tilt a b σ)) (D : Set Site) := by
  intro σ τ h
  refine congrArg Real.exp (congrArg (· - Tilt.rise a b) ?_)
  unfold projection
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ D
  · change b i * (σ i.val).val 0 = b i * (τ i.val).val 0
    rw [h _ hi]
  rw [hd i hi,zero_mul,zero_mul]

theorem second (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : pair 0 b b ≤ K) :
    (tilted a).expect (fun σ => Real.exp (tilt a b σ) ^ 2) ≤ Real.exp (4*K) := by
  rw [← Moment.average]
  have hi := integral_tilted a (F := fun η => Real.exp (2*(projection b 0 η - Tilt.rise a b)))
    (measurable_const.mul ((continuous_projection b 0).measurable.sub measurable_const)).exp
  rw [Tilt.exponential] at hi
  simp only [sq,← Real.exp_add,← two_mul]
  refine hi.trans_le (Real.exp_le_exp.mpr ((Tilt.high ha hb zero_le_two).trans ?_))
  linarith only [hk]

def price (K : ℝ) := 2 * Real.exp (4*K) + 1

theorem price_one (K : ℝ) : 1 < price K :=
  lt_add_of_pos_left _ (mul_pos zero_lt_two (Real.exp_pos _))

theorem step (hs : Disjoint S D) (hd : ∀ i : ↥Λ, i.val ∉ D → b i = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : pair 0 b b ≤ K) (ht : 0 < t)
    (hi : Equator.Prior.cmi (ensemble (tilted a)) ∅ S D ≤ t^2) :
    variation (tilted (a+b)) (tilted a) S ≤ t * price K := by
  have h := variation_bound hs (tilt_depends a hd) (continuous_tilt a b).rexp
    (tilt_law a b) ht
  apply le_of_mul_le_mul_left _ ht
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (second ha hb hk) zero_le_two) (sq_nonneg _)) hi).trans_eq ?_)
  rw [price]
  ring

theorem path (hs : Disjoint S D) (hd : ∀ i : ↥Λ, i.val ∉ D → b i = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : pair 0 b b ≤ K) (ht : 0 < t)
    {N : ℕ} (hi : ∀ g, a ≤ g → g ≤ a + N • b →
      Equator.Prior.cmi (ensemble (tilted g)) ∅ S D ≤ t^2) :
    variation (tilted (a+N • b)) (tilted a) S ≤ N * (t * price K) := by
  induction N with
  | zero => simp [variation]
  | succ N ih =>
    have hn : 0 ≤ N • b := nsmul_nonneg hb N
    rw [succ_nsmul,← add_assoc] at hi ⊢
    have hu := le_add_of_nonneg_right (a := a + N • b) hb
    have h := step hs hd (add_nonneg ha hn) hb hk ht (hi _ (le_add_of_nonneg_right hn) hu)
    have h' := ih fun g hl hr => hi g hl (hr.trans hu)
    refine (variation_triangle _ _ _ S).trans ((add_le_add h h').trans_eq ?_)
    push_cast
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
