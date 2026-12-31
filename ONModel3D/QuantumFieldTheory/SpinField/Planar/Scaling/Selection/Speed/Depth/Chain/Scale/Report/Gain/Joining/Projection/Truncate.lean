module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Coin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Approximate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded family of raw scores with small first-moment tails
gives Cauchy predictions in every fixed moment. In both predictions
we first replace the score by its reading on a common inner box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

variable {X : Type} [Fintype X] {u : Marginals X} {f : ∀ n, Word X n → ℝ}
    {n N a k L₀ : ℕ} {c C d D M : ℝ}

structure Tails (u : Marginals X) (f : ∀ n, Word X n → ℝ) (M d D : ℝ) (L₀ : ℕ) : Prop where
  bounded : ∀ n x, |f n x| ≤ M
  small : ∀ a, L₀ ≤ a → ∀ n, ∀ h : a ≤ n,
    (u n).mean (fun x => |f a (project (box_subset h) x) - f n x|) ≤ D*exp (-(d*a))

def loss (k a : ℕ) (M d D : ℝ) := (1+2*M)*((1+D)*exp (-(d/k*a)))

theorem Tails.moment (h : Tails u f M d D L₀) (hM : 0 < M) (hD : 0 ≤ D)
    (hk : 0 < k) (ha : L₀ ≤ a) (han : a ≤ n) :
    Moment (u n) k (loss k a M d D) (fun x => f n x - f a (project (box_subset han) x)) := by
  refine Moment.of_mean hk (by positivity) (by positivity) ?_ ?_
  · intro x
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (h.bounded n _) (h.bounded a _))
  exact ((u n).mean_mono fun x =>
    le_of_eq (abs_sub_comm _ _)).trans ((h.small a ha n han).trans (root_decay hk hD d a))

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S y, 0 < entries q S y} {b : X → A}

def prediction (u : Marginals X) (b : X → A) (hq : ∀ S y, 0 < entries q S y)
    (f : ∀ n, Word X n → ℝ) (n : ℕ) := predictor (u n) b hq (f n)

theorem Tails.compare (h : Tails u f M d D L₀) (hM : 0 < M) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hk : 0 < k) (hh : Homogeneous q) (hu : Coherent u)
    (hp : ∀ n, Image (u n) (Meet.Taylor.table q hq (box n)) (terminal b))
    (ha : L₀ ≤ a) (han : a ≤ n) (hn : n ≤ N)
    (hs : Balance.Shield (u N) b a (box_subset hn) (C*exp (-(c*n)))) :
    NormLE q k (8*M*((1+C)*exp (-(c/k*n))) + 6 * loss k a M d D)
      (prediction u b hq f N - prediction u b hq f n) := by
  have hw : StatisticalMechanics.move 0 (box n) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset hn
  let g := f a ∘ project (box_subset han)
  have hx : Moment (u N) k (loss k a M d D) (fun x => f N x - g (crop hw x)) := by
    rw [crop_zero (box_subset hn)]
    exact h.moment hM hD hk ha (han.trans hn)
  have h₀ : (0:Site) ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  have hi : StatisticalMechanics.move (-(0:Site)) (box n) ⊆ box n := by
    rw [neg_zero,Tier.move_zero]
  have he := hs.compare hk (by positivity) (root_decay hk hC c n) (hu hw) hi hM
    (g := g) (fun _ => h.bounded _ _) (reads_center hw h₀ (box_subset han) (by omega) (f a))
    hx (h.moment hM hD hk ha han)
  simpa only [prediction,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] using
    Image.align (hp N) (hp n) hh hw hk he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
