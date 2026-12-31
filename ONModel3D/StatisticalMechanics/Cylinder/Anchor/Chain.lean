module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pair.Leg
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Ising
import Mathlib.Tactic

/-! Expanding a constant field two legs at a time. A chain is an open path
between the two field legs. Its end may coincide with its starting site.
The diagonal insertions commute with every step of the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor

open Function MeasureTheory FixedCenter.Large FixedCenter.Four.Pair Stiffness

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {h : ℝ}
    {f g : (V → ℝ) → ℝ}

def chain (J : V → V → ℝ) (h : ℝ) : ℕ → ((V → ℝ) → ℝ) → (V → ℝ) → ℝ
  | 0, f => f
  | k+1, f => fun x => h^2 / ((2*k+2:ℕ):ℝ) * ∑ i, ∑ j, track J i j (chain J h k f) x

def trace (J : V → V → ℝ) (s : Finset V) (f : (V → ℝ) → ℝ) (x : V → ℝ) :=
  ∑ i ∈ s, track J i i f x

def square (s : Finset V) (x : V → ℝ) := ∑ i ∈ s, (x i)^2

omit [DecidableEq V] in
theorem smooth_square (s : Finset V) : ContDiff ℝ 1 (square s) := by
  unfold square
  fun_prop

theorem smooth_track (i j : V) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (track J i j f) := by
  apply Mark.contDiff_path (n := 1)
  intro k
  unfold Mark.pin
  split_ifs
  exacts [hf,contDiff_const]

theorem smooth_chain (k : ℕ) (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 (chain J h k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [chain]
    exact contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => smooth_track i j ih)

theorem continuous_chain (k : ℕ) (hf : Continuous f) : Continuous (chain J h k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [chain]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_track J i j ih)

theorem continuous_trace (s : Finset V) (hf : Continuous f) : Continuous (trace J s f) :=
  continuous_finsetSum _ fun i _ => continuous_track J i i hf

theorem chain_nonneg (hJ : ∀ i j, 0 ≤ J i j) (k : ℕ) (hf : ∀ x, 0 ≤ f x)
    (x : V → ℝ) : 0 ≤ chain J h k f x := by
  induction k generalizing x with
  | zero => exact hf x
  | succ k ih =>
    rw [chain]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Wick.path_nonneg hJ (fun l y => ?_) i x)
    unfold Mark.pin
    split_ifs
    exacts [ih y, le_rfl]

theorem chain_add (J : V → V → ℝ) (h : ℝ) (k : ℕ) (hf : Continuous f) (hg : Continuous g) :
    chain J h k (fun x => f x + g x) = fun x => chain J h k f x + chain J h k g x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [chain, ih, track_add J _ _ (continuous_chain k hf) (continuous_chain k hg),
      Finset.sum_add_distrib,mul_add]

theorem chain_mul (J : V → V → ℝ) (h : ℝ) (k : ℕ) (u : ℝ) (hf : Continuous f) :
    chain J h k (fun x => u * f x) = fun x => u * chain J h k f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [chain, ih, track_const_mul J _ _ u (continuous_chain k hf), ← Finset.mul_sum]
    ring

theorem chain_mono (hJ : ∀ i j, 0 ≤ J i j) (k : ℕ) (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ y, f y ≤ g y) (x : V → ℝ) :
    chain J h k f x ≤ chain J h k g x := by
  have hh := chain_nonneg (h := h) hJ k (f := fun y => g y + (-1) * f y)
    (fun y => by linarith [hle y]) x
  rw [chain_add (g := fun y => (-1) * f y) J h k hg (continuous_const.mul hf),
    chain_mul J h k (-1) hf] at hh
  linarith

theorem track_chain (J : V → V → ℝ) (h : ℝ) (i j : V) (k : ℕ) (hf : Continuous f) :
    track J i j (chain J h k f) = chain J h k (track J i j f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc (l m : V) := continuous_track J l m (continuous_chain (J := J) (h := h) k hf)
    have hu (l : V) : Continuous fun x => ∑ m, track J l m (chain J h k f) x :=
      continuous_finsetSum _ fun m _ => hc l m
    rw [chain, chain, track_const_mul J i j _ (continuous_finsetSum _ fun l _ => hu l),
      track_sum J i j _ hu]
    simp only [track_sum J i j _ (hc _), track_comm J i j _ _ (continuous_chain k hf), ih]

theorem trace_chain (J : V → V → ℝ) (h : ℝ) (s : Finset V) (k : ℕ) (hf : Continuous f) :
    trace J s (chain J h k f) = chain J h k (trace J s f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he := chain_mul J h k 0 hf
    unfold trace
    simpa only [Finset.sum_empty,zero_mul] using he.symm
  | insert i s hi ih =>
    have he (g : (V → ℝ) → ℝ) : trace J (insert i s) g =
        fun x => track J i i g x + trace J s g x := by
      funext x
      rw [trace,Finset.sum_insert hi]
      rfl
    rw [he, he, chain_add J h k (continuous_track J i i hf) (continuous_trace s hf),
      ← ih, track_chain J h i i k hf]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Anchor
end
