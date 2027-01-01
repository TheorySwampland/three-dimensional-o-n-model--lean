module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescale a local test once before making a formal substitution
on an exponentially growing panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Filter Asymptotics Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Meet.Taylor (slow_add slow_const slow_pow slow_of_poly)
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m N i : ℕ} {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {R S : ℕ → ℕ}
    {f : ∀ s, (↥(box (R s)) → A) → ℝ} {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {C : ℝ}

open Window
open Reverse (normAt normAt_nonneg normAt_mono)
open Word.Arm (Sampling)

variable [MeasurableSpace A] [BorelSpace A] {z : ℕ → Letters A} {M d : ℕ}
    {u : ∀ k, Sampling X (k+1)}


open Real (exp)

theorem wide_price {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : y ≤ exp x)
    (hC : 0 ≤ C) (d : ℕ) :
    exp (-(d*x)) * (C*(1+y)^d) ≤ C*2^d := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _),Real.exp_natCast_mul]
  have h : 1+y ≤ 2*exp x := by linarith only [Real.one_le_exp hx,hr]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h d) hC).trans_eq ?_
  rw [mul_pow]
  ring

theorem wide_substitute (ha : PositiveScale l a)
    {t b B : ℕ}
    (h : ∀ i ≤ k, ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ N ≤ S s, ∀ f : Reverse.Test A N,
      Allowed (z s) t b f →
      ‖(evaluate N f).compContinuousMultilinearMap ((F s).terms i)‖ ≤ C*(1+(N:ℝ))^d)
    {j : ℕ → ℕ} (hj : Tendsto j l g)
    (hR : ∀ᶠ s in l, (R s:ℝ) ≤ exp (B*window a s))
    (hS : ∀ᶠ s in l, R s ≤ S (j s))
    (hf : ∀ᶠ s in l, Allowed (z (j s)) t b (f s))
    {p : ℕ → FormalMultilinearSeries ℝ X X} (hp : Controlled l a p) :
    ∀ᶠ s in l, ‖(functional F j R (fun r => exp (-(d*(B*window a r))) • f r) s).comp
      (p s) k‖ ≤ exp (1*window a s) := by
  apply slow_exp ha _ one_pos
  apply Slow.norm
  apply composition ha hp
  intro i hi δ hδ
  obtain ⟨C,hC,he⟩ := h i hi
  refine IsBigO.trans ?_ (slow_const ha (C*2^d) δ hδ)
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [ha.large,hR,hS,hf,hj.eventually he] with s hs hr hs' hf he
  change ‖(evaluate (R s) (exp (-(d*(B*window a s))) • f s)).compContinuousMultilinearMap
    ((F (j s)).terms i)‖ ≤ C*2^d
  rw [scaled,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left (he _ hs' _ hf) (Real.exp_pos _).le).trans
    (wide_price (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hs)) (Nat.cast_nonneg _) hr hC d)

omit [MeasurableSpace A] [BorelSpace A] in
theorem undo_price {x : ℝ} {B : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => X) (Test.Dual A))
    (f : Reverse.Test A N)
    (h : ‖(evaluate N (exp (-(d*(B*x))) • f)).compContinuousMultilinearMap T‖ ≤ exp (1*x)) :
    ‖(evaluate N f).compContinuousMultilinearMap T‖ ≤ exp (((d:ℝ)*B+1)*x) := by
  rw [scaled,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at h
  rw [add_mul,mul_assoc,Real.exp_add]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
