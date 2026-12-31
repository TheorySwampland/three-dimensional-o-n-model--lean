module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Recipe
import Mathlib.Tactic.Positivity

/-! Allow explicit Taylor coefficients of each labelled input.
Taking a derivative uses the same graph operation for every label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Finset
open Acceleration.Start (Operation Recipe)

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {l k m n : ℕ} {D : Operation G}

def jet (D : Operation G) (P : ℕ → V [×l]→L[ℝ] G) : ℕ → ℕ → V [×l]→L[ℝ] G
  | 0 => P
  | k+1 => D.step k (jet D P k)

theorem next (D : Operation G) (P : ℕ → V [×l]→L[ℝ] G) (k m : ℕ) (v : Fin l → V) :
    jet D P (k+1) m v = ((m+1:ℕ):ℝ) • D.relax k (jet D P k (m+1) v) +
      ∑ i ∈ range (m+1), D.insert k i (jet D P k (m-i) v) :=
  D.step_apply k (jet D P k) m v

theorem cost {A C : ℝ} (h : D.Expense n C) {P : ℕ → V [×l]→L[ℝ] G}
    (ha : 0 ≤ A) (hp : ∀ i ≤ n, ‖P i‖ ≤ A*(2*C)^i) (hk : k+m ≤ n) :
    ‖jet D P k m‖ ≤ (4*C*n)^k * A * (2*C)^m := by
  have hc := zero_lt_one.trans_le h.one
  induction k generalizing m with
  | zero =>
    rw [jet,pow_zero,one_mul]
    exact hp _ (by omega)
  | succ k ih =>
    rw [jet,pow_succ',mul_assoc (4*C*n) ((4*C*n)^k)]
    exact Operation.step_bound h (by omega) (by omega) (by positivity) _ fun i hi =>
      ih (m := i) (by omega)

structure Support (D : Operation G) (cut : ℕ → Submodule ℝ G) : Prop where
  mono : Monotone cut
  relax : ∀ k a x, x ∈ cut a → D.relax k x ∈ cut a
  insert : ∀ k i a x, x ∈ cut a → D.insert k i x ∈ cut (a+1)

theorem Support.jet_mem {cut : ℕ → Submodule ℝ G} (h : Support D cut)
    (P : ℕ → V [×l]→L[ℝ] G) (v : Fin l → V) (hp : ∀ i, P i v ∈ cut (l+i)) (k m : ℕ) :
    jet D P k m v ∈ cut (l+k+m) := by
  induction k generalizing m with
  | zero =>
    rw [jet,Nat.add_zero]
    exact hp m
  | succ k ih =>
    rw [next]
    refine (cut _).add_mem ((cut _).smul_mem _ ?_) ((cut _).sum_mem fun i _ => ?_)
    · exact h.mono (show l+k+(m+1) ≤ l+(k+1)+m by omega) (h.relax _ _ _ (ih _))
    · exact h.mono (show l+k+(m-i)+1 ≤ l+(k+1)+m by omega) (h.insert _ _ _ _ (ih _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
