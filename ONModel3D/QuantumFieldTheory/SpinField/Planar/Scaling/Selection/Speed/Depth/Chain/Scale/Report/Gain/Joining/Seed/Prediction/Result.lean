module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Experiment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use a single deterministic clipping schedule for all experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory Reference
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Word)
open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (clip_test)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] {k : ℕ} {d H : ℝ}

def budget (H d : ℝ) (k : ℕ) := 5*H*exp (d*k)

theorem budget_one (hH : 1 ≤ H) (hd : 0 < d) (k : ℕ) : 1 ≤ budget H d k :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hH)
    (Real.one_le_exp (by positivity))

private theorem rate (r k : ℕ) (d H : ℝ) :
    H*exp (-(d*k*r)) + 2*(H/exp (d*r)^k) + 2*exp (d*r)*(H*exp (-(d*(k+1:ℕ)*r))) =
      budget H d k*exp (-(d*k*(r+1:ℕ))) := by
  have h₁ : 2*exp (d*r)*(H*exp (-(d*(k+1:ℕ)*r))) = 2*H*exp (-(d*k*r)) := by
    rw [mul_mul_mul_comm,← Real.exp_add]
    congr 2
    push_cast
    ring
  have h₂ : budget H d k*exp (-(d*k*(r+1:ℕ))) = 5*H*exp (-(d*k*r)) := by
    rw [budget,mul_assoc,← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [h₁,h₂,div_eq_mul_inv,← Real.exp_natCast_mul,← Real.exp_neg,
    show (k:ℝ)*(d*r) = d*k*r by ring]
  ring

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    {e : ∀ i, Experiment A (Ω i)}

def Estimates (l : Filter ι) (e : ∀ i, Experiment A (Ω i)) (k : ℕ) (d H : ℝ) : Prop :=
  ∀ v r, ∀ᶠ i in l, (e i).Step v k r H (H*exp (-(d*k*r))) (H*exp (-(d*(k+1:ℕ)*r)))

theorem Estimates.stable (h : Estimates l e k d H) (hH : 1 ≤ H) (hd : 0 < d) :
    Stable l (fun i => (e i).law) (fun i => (e i).prediction d) k d (budget H d k) := by
  intro v r
  have h₀ : 0 ≤ H := zero_le_one.trans hH
  cases r with
  | zero =>
    refine .of_forall fun i => ⟨((e i).shown v 0).nonneg,(e i).increment_bound v hd,?_⟩
    simp only [increments,Experiment.base,abs_zero,mul_zero,sum_const_zero]
    exact mul_nonneg (zero_le_one.trans (budget_one hH hd k)) (Real.exp_pos _).le
  | succ r =>
    filter_upwards [h v r] with i hi
    exact ⟨((e i).shown v _).nonneg,(e i).increment_bound v hd,
      (hi.price hd h₀).trans_eq (rate r k d H)⟩

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {t : Tariff}

theorem Estimates.initial [l.NeBot] (h : Estimates l e k d H) (hH : 1 ≤ H) (hd : 0 < d)
    (hk : 0 < k) (hq : Arrives l (fun i => (e i).law) p) (hp : ∀ S x, 0 < entries p S x)
    (ht : Trials l (fun i => (e i).law) (fun i => increments ((e i).prediction d)) t) :
    ∃ f, Trial.Whole p f t.M t.core t.start t.K t.k t.c ∧
      Carrier.Decays p k (d/k/2) (2*budget H d k*(1-exp (-(d/k/2)))⁻¹) f :=
  (h.stable hH hd).initial hq hp hk hd (budget_one hH hd k) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
