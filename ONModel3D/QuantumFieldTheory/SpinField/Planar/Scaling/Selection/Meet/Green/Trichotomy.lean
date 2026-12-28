module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Margin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Construct the fixed Green row from two one-step contractions
and the neutral projection. Relate coefficient perturbations directly
to the original two linearized equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {H G X E F : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L R : H →L[ℝ] G} {P : H →L[ℝ] X} {ρ K : ℝ}

/-- Repeated contraction followed by the reconstruction map. This
also handles a missing stable or unstable space. -/
def evolve (B : E →L[ℝ] H) (D : E →L[ℝ] E) : ℕ → E →L[ℝ] H
  | 0 => B
  | k+1 => (evolve B D k).comp D

theorem evolve_bound (B : E →L[ℝ] H) {D : E →L[ℝ] E}
    (hd : ‖D‖ ≤ exp (-ρ)) (k : ℕ) : ‖evolve B D k‖ ≤ ‖B‖ * exp (-ρ*k) := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    rw [evolve]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ih hd (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc]

theorem channel_bound {B : E →L[ℝ] H} {D : E →L[ℝ] E} {W : G →L[ℝ] E}
    (hd : ‖D‖ ≤ exp (-ρ)) (hw : ‖B‖*‖W‖ ≤ K) (k : ℕ) :
    ‖(evolve B D k).comp W‖ ≤ K * exp (-ρ*k) := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (evolve_bound B hd k) (norm_nonneg _)).trans ?_)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right hw (exp_pos _).le

/-- An algebraic decomposition into stable and unstable contractions
and one neutral direction fixed by the detector. The two sides of the
pencil can both be singular. -/
structure Trichotomy (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L R : H →L[ℝ] G) (P : H →L[ℝ] X) (ρ K : ℝ) where
  inject : E →L[ℝ] H
  reverse : F →L[ℝ] H
  past : G →L[ℝ] E
  future : G →L[ℝ] F
  forward : E →L[ℝ] E
  backward : F →L[ℝ] F
  neutral : G →L[ℝ] H
  anchor : X →L[ℝ] H
  split : ∀ x, inject (past (R x)) + reverse (future (L x)) + anchor (P x) = x
  propagate : ∀ x, forward (past (R x)) = past (L x)
  return_step : ∀ x, backward (future (L x)) = future (R x)
  right : ∀ x, neutral (R x) = anchor (P x)
  left : ∀ x, neutral (L x) = anchor (P x)
  stable : ‖forward‖ ≤ exp (-ρ)
  unstable : ‖backward‖ ≤ exp (-ρ)
  past_bound : ‖inject‖*‖past‖ ≤ K
  future_bound : ‖reverse‖*‖future‖ ≤ K
  neutral_bound : ‖neutral‖ ≤ K
  anchor_bound : ‖anchor‖ ≤ K

def Trichotomy.mode (h : Trichotomy E F L R P ρ K) : Mode L R P ρ K where
  stable k := (evolve h.inject h.forward k).comp h.past
  unstable k := (evolve h.reverse h.backward k).comp h.future
  neutral := h.neutral
  anchor := h.anchor
  split := h.split
  forward k x := congrArg (evolve h.inject h.forward k) (h.propagate x)
  backward k x := congrArg (evolve h.reverse h.backward k) (h.return_step x)
  right := h.right
  left := h.left
  stable_bound := channel_bound h.stable h.past_bound
  unstable_bound := channel_bound h.unstable h.future_bound
  neutral_bound := h.neutral_bound
  anchor_bound := h.anchor_bound

theorem equation_bound (L R : H →L[ℝ] G) (i : ℤ) :
    ‖equation L R i‖ ≤ ‖R‖ + ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖R x.2.2 - L x.2.1‖ ≤ _
  have hx : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def x]; exact le_max_right _ _
  have h₁ : ‖x.2.1‖ ≤ ‖x.2‖ := by rw [Prod.norm_def x.2]; exact le_max_left _ _
  have h₂ : ‖x.2.2‖ ≤ ‖x.2‖ := by rw [Prod.norm_def x.2]; exact le_max_right _ _
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (R.le_opNorm_of_le (h₂.trans hx))
    (L.le_opNorm_of_le (h₁.trans hx)))

theorem equation_difference (L R U V : H →L[ℝ] G) (i : ℤ) :
    ‖equation L R i - equation U V i‖ ≤ ‖R-V‖ + ‖L-U‖ := by
  have he : equation L R i - equation U V i = equation (L-U) (R-V) i := by
    apply ContinuousLinearMap.ext
    intro x
    change (R x.2.2 - L x.2.1) - (V x.2.2 - U x.2.1) =
      (R x.2.2 - V x.2.2) - (L x.2.1 - U x.2.1)
    abel
  rw [he]
  exact equation_bound _ _ _

/-- Input for the finite comparison in terms of the two original
one-step maps and the fixed trichotomy. -/
theorem Trichotomy.test {ι : Type*} {a : ι → ℝ} {s : ι} {m D : ℕ}
    {U V : ℤ → H →L[ℝ] G} {z : ℤ → H} {B C δ d r W : ℝ}
    (h : Trichotomy E F L R P ρ K) (hK : 0 ≤ K) (hL : ‖R‖+‖L‖ ≤ K)
    (hz : ∀ i : ℤ, i.natAbs ≤ depth a D s → ‖z i‖ ≤ B)
    (hp : ‖P (z 0)‖ ≤ C*(‖r‖ + rate a (m+1) s))
    (hu : ∀ i : ℤ, i.natAbs < depth a D s →
      ‖V i (z (i+1)) - U i (z i)‖ ≤ C * (‖r‖ + rate a (m+1) s))
    (he : ∀ i : ℤ, i.natAbs < depth a D s → ‖R - V i‖ + ‖L - U i‖ ≤ δ)
    {i : ℤ} (hi : (i.natAbs:ℝ) ≤ W * window a s) (hd : ‖d‖ ≤ C * ‖z i‖) :
    Test H G X a s m D (modeCost ρ K) ρ W B C δ d r :=
  ⟨P,equation L R,fun j => equation (U j) (V j) j,z,i,⟨h.mode.response hK⟩,
    fun j => (equation_bound _ _ j).trans (hL.trans (modeCost_ge ρ hK)),
    ⟨hz,hp,hu,fun j hj => (equation_difference _ _ _ _ j).trans (he j hj)⟩,hi,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
