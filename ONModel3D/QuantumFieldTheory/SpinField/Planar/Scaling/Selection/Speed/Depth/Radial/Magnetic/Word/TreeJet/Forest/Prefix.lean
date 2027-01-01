module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Forest.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Extend a chain certificate by one wall without changing earlier costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Network Network.Diagram
open Filter Finset Real WordJet PowerSeries
open Arm (Rate Segment Split bill total)
open scoped Classical Topology

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {T C r D z q H M ε c δ L : ℝ} {a : Rate} {m n j k : ℕ}

theorem first_control {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hw : u ≤ M*z + η) (hp : b ≤ M*z + η) :
    Control q M ε η z 0 (fun _ => u) (fun _ => b) :=
  ⟨fun _ => hu,fun _ => hb,hw,hp,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

def extend (n : ℕ) (w : ℕ → ℝ) (u : ℝ) (j : ℕ) := if j ≤ n then w j else u

theorem extend_top (n : ℕ) (w : ℕ → ℝ) (u : ℝ) : extend n w u (n+1) = u :=
  ite_eq_right (by omega)

theorem Control.extend_next {w p : ℕ → ℝ} {u b : ℝ} (h : Control q M ε η z n w p)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hw : u ≤ M*p n + ε*w n + η) (hp : b ≤ q*p n + ε*w n + η) :
    Control q M ε η z (n+1) (extend n w u) (extend n p b) := by
  refine ⟨fun i => ?_,fun i => ?_,?_,?_,fun i hi => ?_,fun i hi => ?_⟩
  · unfold extend
    split
    · exact h.local_pos i
    exact hu
  · unfold extend
    split
    · exact h.predicted_pos i
    exact hb
  · simpa only [extend,ite_eq_left (Nat.zero_le _)] using h.local_first
  · simpa only [extend,ite_eq_left (Nat.zero_le _)] using h.predicted_first
  · simp only [extend,ite_eq_left (show i ≤ n by omega)]
    split
    · exact h.local_next _ (by omega)
    obtain rfl : i = n := by omega
    exact hw
  simp only [extend,ite_eq_left (show i ≤ n by omega)]
  split
  · exact h.predicted_next _ (by omega)
  obtain rfl : i = n := by omega
  exact hp

structure PricePair where
  abs : ℝ
  point : ℝ
  abs_nonneg : 0 ≤ abs
  point_nonneg : 0 ≤ point

def Start (M η z : ℝ) (u : PricePair) := u.abs ≤ M*z + η ∧ u.point ≤ M*z + η

def Next (q M ε η : ℝ) (u v : PricePair) :=
  v.abs ≤ M*u.point + ε*u.abs + η ∧ v.point ≤ q*u.point + ε*u.abs + η

theorem prefixes (P : ℕ → PricePair → Prop)
    (base : ∃ x, P 0 x ∧ Start M η z x)
    (step : ∀ i < n, ∀ x, P i x → ∃ y, P (i+1) y ∧ Next q M ε η x y) :
    ∃ x, P n x ∧ ∃ w p, Control q M ε η z n w p ∧
      w n = x.abs ∧ p n = x.point := by
  induction n with
  | zero =>
    obtain ⟨x,hx,he⟩ := base
    exact ⟨x,hx,_,_,first_control x.abs_nonneg x.point_nonneg he.1 he.2,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,w,p,he,hw,hp⟩ := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    obtain ⟨y,hy,hs⟩ := step n (Nat.lt_succ_self _) x hx
    refine ⟨y,hy,_,_,he.extend_next y.abs_nonneg y.point_nonneg ?_ ?_,
      extend_top ..,extend_top ..⟩
    · rw [hw,hp]
      exact hs.1
    rw [hw,hp]
    exact hs.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
