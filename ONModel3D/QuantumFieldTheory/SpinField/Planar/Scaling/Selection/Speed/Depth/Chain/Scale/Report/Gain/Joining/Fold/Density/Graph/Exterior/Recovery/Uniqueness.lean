module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tower
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Isolate the constant part of the residual. Two approximate measurements with the same forcing agree to arbitrary precision at every shared order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Meet Network Resolve
open Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w γ : ℕ → ℝ} {n : ℕ} {m j : ℤ}
    {f g : ℕ → Observation X D E}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

section

variable {A B : ℕ → Row X E} {u J : ℕ → Signal X D E} {H : E →L[ℝ] E}

def full (A : ℕ → Row X E) (u : ℕ → Signal X D E) (n : ℕ) : Signal X D E :=
  ∑ i ∈ Finset.range (n+1), move (A i) (u (n-i))

def residual (H : E →L[ℝ] E) (A B : ℕ → Row X E) (u J : ℕ → Signal X D E)
    (n : ℕ) : Signal X D E :=
  ((fun s x y t => H (u n s x y t)) - full A u n) + full B u n - J n

def principal (H : E →L[ℝ] E) (A B : ℕ → Row X E) :=
  system H (fun s => A 0 s 0) (fun s => B 0 s 0)

omit [NormedAddCommGroup X] [NormedAddCommGroup D] [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem full_split (A : ℕ → Row X E) (u : ℕ → Signal X D E) (n : ℕ) :
    full A u n = move (A 0) (u n) + lower A u n := by
  rw [full,Finset.sum_range_succ',Nat.sub_zero,add_comm]
  rfl

omit [NormedAddCommGroup X] [NormedAddCommGroup D] [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem lower_sub (A B : ℕ → Row X E) (u : ℕ → Signal X D E) (n : ℕ) :
    lower (B-A) u n = lower B u n - lower A u n := by
  rw [lower,lower,lower,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => rfl

omit [NormedAddCommGroup D] [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem residual_split (H : E →L[ℝ] E)
    (ha : ∀ᶠ s in l, ∀ x, A 0 s x = A 0 s 0) (hb : ∀ᶠ s in l, ∀ x, B 0 s x = B 0 s 0)
    (u J : ℕ → Signal X D E) (n : ℕ) :
    ∀ᶠ s in l, residual H A B u J n s =
      (act (principal H A B) (u n) - (J n - lower (B-A) u n)) s := by
  filter_upwards [ha,hb] with s hs ht
  rw [residual,full_split,full_split,lower_sub]
  funext x y t
  simp only [Pi.sub_apply,Pi.add_apply,act,move,hs x,ht x]
  change _ = H (u n s x y t) - A 0 s 0 (u n s x y) t +
    B 0 s 0 (u n s x y) t - _
  abel

omit [NormedSpace ℝ X] in
theorem Pays.sub {A B : Row X E} (ha : Pays l γ A) (hb : Pays l γ B)
    (hγ : ∀ i, 0 < γ i) : Pays l γ (A-B) := by
  intro i
  obtain ⟨C,hC,h⟩ := ha i
  obtain ⟨F,hF,h'⟩ := hb i
  refine ⟨C+F,add_nonneg hC hF,?_⟩
  filter_upwards [h,h'] with s hs ht x hx q M hq
  rw [add_mul]
  exact rated_sub (hγ i) (hs x hx q M hq) (ht x hx q M hq)

theorem Graded.sub {A B : Row X E} (ha : Graded l D n A) (hb : Graded l D n B) :
    Graded l D n (A-B) := by
  intro r
  filter_upwards [ha r,hb r] with s hs ht a hp
  exact (hs a hp).sub (ht a hp)

end

section

variable {H : E →L[ℝ] E} {A B : ℕ → Row X E} {u z J : ℕ → Signal X D E}

structure Regular (l : Filter ℕ) (w γ : ℕ → ℝ) (H : E →L[ℝ] E)
    (A B : ℕ → Row X E) : Prop where
  invert : Stable l w γ (principal H A B)
  first : ∀ i, Pays l γ (A i)
  second : ∀ i, Pays l γ (B i)
  fixed : ∀ᶠ s in l, ∀ x, A 0 s x = A 0 s 0
  base : ∀ᶠ s in l, ∀ x, B 0 s x = B 0 s 0

namespace Regular

omit [NormedSpace ℝ X] [NormedSpace ℝ D] in
theorem unique (h : Regular l w γ H A B) (hw : PositiveScale l w)
    (hg : ∀ i, 0 < γ i) (N : ℕ)
    (hu : ∀ n ≤ N, Order l w γ (-1) (u n))
    (hz : ∀ n ≤ N, Order l w γ (-1) (z n))
    (he : ∀ n ≤ N, Negligible l w γ (residual H A B u J n))
    (hf : ∀ n ≤ N, Negligible l w γ (residual H A B z J n)) :
    ∀ n ≤ N, Negligible l w γ (u n-z n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let Q := principal H A B
    have hk (i : ℕ) : Pays l γ ((B-A) (i+1)) := (h.second _).sub (h.first _) hg
    have hl := lower_error hg hk (z := u) (u := z) (n := n)
      (fun j hj => ih j hj (hj.le.trans hn))
    have ha : Negligible l w γ (act Q (u n-z n)) := by
      intro m
      refine ((((he n hn).sub (hf n hn) hg).sub hl hg) m).replace ?_
      filter_upwards [residual_split H h.fixed h.base u J n,
        residual_split H h.fixed h.base z J n] with s hs ht
      have hd : act Q (u n-z n) = act Q (u n) - act Q (z n) := by
        funext t x y
        exact map_sub (Q t) _ _
      rw [Pi.sub_apply,Pi.sub_apply,hs,ht,hd]
      simp only [Pi.sub_apply,Q]
      abel
    exact h.invert.negligible hw
      (h.invert.bounded hw ((hu n hn).sub (hz n hn) hg) (ha 0)) ha

theorem restore (h : Regular l w γ H A B) (hw : PositiveScale l w)
    (hg : ∀ i, 0 < γ i)
    (hA : ∀ i, Graded l D i (A i)) (hB : ∀ i, Graded l D i (B i))
    (hJ : ∀ n, Order l w γ 0 (J n)) (hj : ∀ n, ∀ᶠ s in l, Polynomial n (J n s))
    (hu : ∀ n, Order l w γ (-1) (u n))
    (he : ∀ n, Negligible l w γ (residual H A B u J n)) (p : ∀ n, Probe X D n) (n : ℕ) :
    Order l w γ 0 (u n) ∧ Negligible l w γ (chosen p u n - u n) := by
  refine tower (K := B-A) hw hg h.invert (fun i => (h.second _).sub (h.first _) hg)
    (fun i => (hB _).sub (hA _)) hJ hj hu (fun j m => ?_) p n
  exact (he j m).replace (residual_split H h.fixed h.base u J j)

end Regular

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
